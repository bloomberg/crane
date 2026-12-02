#pragma once
/// @file
/// Concurrent hash table built on STM and vector effects.
///
/// Flavor-independent implementation: import a flavour's vector mappings
/// (`External.Vector` or `External.VectorBDE`) before extraction. Every bucket
/// is a TVar of `Monads.STM` holding an association list, the one value type of
/// the table's TVars; the vector of buckets never changes once built, so a
/// bucket is picked outside the transaction that reads it. A table and its
/// operations are polymorphic in the `STM.TVars`. The CHT::max function needs a
/// flavor-specific operation mapping, an `OperationMapping (Ref CHT.max)`
/// calling `std::max` or `bsl::max`.

#include "crane_fn.h"
#include "shared_block.h"
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <stm_adapter.h>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

/// Polymorphic lists and some operations
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

template <typename K, typename V> struct CHT {
  crane::fn<bool(K, K)> cht_eqb;
  crane::fn<int64_t(K)> cht_hash;
  std::vector<stm::TVar<List<std::pair<K, V>>>> cht_buckets;
  int64_t cht_nbuckets;
  stm::TVar<List<std::pair<K, V>>> cht_fallback;

  /// The bucket of @p k: its hash modulo the bucket count.
  stm::TVar<List<std::pair<K, V>>> bucket_of(const K &k) const {
    auto _once1 = this->cht_hash(k);
    auto &&_once2 = this->cht_nbuckets;
    int64_t i = _once2 == 0 ? _once1 : _once1 % (_once2 | (_once2 == 0));
    return this->cht_buckets.at(i);
  }

  /// The value bound to @p k in its bucket @p b.
  std::optional<V> stm_get(const stm::TVar<List<std::pair<K, V>>> &b,
                           const K &k) const {
    List<std::pair<K, V>> xs = stm::readTVar(b);
    return CHT<int, int>::template assoc_lookup<K, V>(this->cht_eqb, k, xs);
  }

  /// Bind @p k to @p v in its bucket @p b, replacing any old binding.
  void stm_put(const stm::TVar<List<std::pair<K, V>>> &b, const K &k,
               const V &v) const {
    List<std::pair<K, V>> xs = stm::readTVar(b);
    stm::writeTVar(b, CHT<int, int>::template assoc_insert_or_replace<K, V>(
                          this->cht_eqb, k, v, xs));
  }

  /// Unbind @p k in its bucket @p b, returning its old value; writes only if
  /// @p k was bound.
  std::optional<V> stm_delete(const stm::TVar<List<std::pair<K, V>>> &b,
                              const K &k) const {
    List<std::pair<K, V>> xs = stm::readTVar(b);
    std::pair<std::optional<V>, List<std::pair<K, V>>> p =
        CHT<int, int>::template assoc_remove<K, V>(this->cht_eqb, k, xs);
    auto _cs = p.first;
    if (_cs.has_value()) {
      stm::writeTVar(b, std::move(p.second));
      return std::move(p.first);
    }
    return std::move(p.first);
  }

  /// Rebind @p k to @p f of its old value in its bucket @p b, returning the new
  /// one.
  ///
  /// @tparam F2 callable for parameter @p f
  template <typename F2>
    requires std::is_invocable_r_v<V, F2 &, std::optional<V> &&>
  V stm_update(const stm::TVar<List<std::pair<K, V>>> &b, const K &k,
               F2 &&f) const {
    List<std::pair<K, V>> xs = stm::readTVar(b);
    V v = f(CHT<int, int>::template assoc_lookup<K, V>(this->cht_eqb, k, xs));
    stm::writeTVar(b, CHT<int, int>::template assoc_insert_or_replace<K, V>(
                          this->cht_eqb, k, v, xs));
    return v;
  }

  /// @p k's value in its bucket @p b, or @p dflt where it is unbound.
  V stm_get_or(const stm::TVar<List<std::pair<K, V>>> &b, const K &k,
               const V &dflt) const {
    std::optional<V> v = this->stm_get(b, k);
    if (v.has_value()) {
      const V &x = *v;
      return x;
    }
    return dflt;
  }

  /// CHT::stm_put as its own transaction.
  void put(const K &k, const V &v) const {
    stm::TVar<List<std::pair<K, V>>> b = this->bucket_of(k);
    return stm::atomically([&] { return this->stm_put(std::move(b), k, v); });
  }

  /// CHT::stm_get as its own transaction.
  std::optional<V> get(const K &k) const {
    stm::TVar<List<std::pair<K, V>>> b = this->bucket_of(k);
    return stm::atomically([&] { return this->stm_get(std::move(b), k); });
  }

  /// CHT::stm_delete as its own transaction.
  std::optional<V> hash_delete(const K &k) const {
    stm::TVar<List<std::pair<K, V>>> b = this->bucket_of(k);
    return stm::atomically([&] { return this->stm_delete(std::move(b), k); });
  }

  /// CHT::stm_update as its own transaction.
  template <typename F1> V hash_update(const K &k, F1 &&f) const {
    stm::TVar<List<std::pair<K, V>>> b = this->bucket_of(k);
    return stm::atomically([&] {
      return this->stm_update(std::move(b), k, f);
    });
  }

  /// CHT::stm_get_or as its own transaction.
  V get_or(const K &k, const V &dflt) const {
    stm::TVar<List<std::pair<K, V>>> b = this->bucket_of(k);
    return stm::atomically(
        [&] { return this->stm_get_or(std::move(b), k, dflt); });
  }

  /// The value of the first pair whose key is @p eqb-equal to @p k.
  template <typename T1, typename T2, typename F0>
  static std::optional<T2> assoc_lookup(F0 &&eqb, const T1 &k,
                                        const List<std::pair<T1, T2>> &xs) {
    if (std::holds_alternative<typename List<std::pair<T1, T2>>::Nil>(xs.v())) {
      return std::optional<T2>();
    } else {
      const auto &[p, tl] =
          std::get<typename List<std::pair<T1, T2>>::Cons>(xs.v());
      const auto &[k_, v] = p;
      return eqb(k, k_)
          ? std::make_optional<T2>(v)
          : CHT<int, int>::template assoc_lookup<T1, T2>(eqb, k, *tl);
    }
  }

  /// Replace the first binding of @p k in place, or append one.
  template <typename T1, typename T2, typename F0>
  static List<std::pair<T1, T2>>
  assoc_insert_or_replace(F0 &&eqb, const T1 &k, const T2 &v,
                          const List<std::pair<T1, T2>> &xs) {
    if (std::holds_alternative<typename List<std::pair<T1, T2>>::Nil>(xs.v())) {
      return List<std::pair<T1, T2>>::cons(std::make_pair(k, v),
                                           List<std::pair<T1, T2>>::nil());
    } else {
      const auto &[p, tl] =
          std::get<typename List<std::pair<T1, T2>>::Cons>(xs.v());
      const auto &[k_, v_] = p;
      return eqb(k, k_)
          ? List<std::pair<T1, T2>>::cons(std::make_pair(k, v),
                                          crane::shared_child(tl))
          : List<std::pair<T1, T2>>::cons(
                std::make_pair(k_, v_),
                CHT<int, int>::template assoc_insert_or_replace<T1, T2>(eqb, k,
                                                                        v,
                                                                        *tl));
    }
  }

  /// Remove the first binding of @p k, returning its value and the rest.
  template <typename T1, typename T2, typename F0>
  static std::pair<std::optional<T2>, List<std::pair<T1, T2>>>
  assoc_remove(F0 &&eqb, const T1 &k, const List<std::pair<T1, T2>> &xs) {
    if (std::holds_alternative<typename List<std::pair<T1, T2>>::Nil>(xs.v())) {
      return std::make_pair(std::optional<T2>(), xs);
    } else {
      const auto &[p, tl] =
          std::get<typename List<std::pair<T1, T2>>::Cons>(xs.v());
      const auto &[k_, v_] = p;
      if (eqb(k, k_)) {
        return std::make_pair(std::make_optional<T2>(v_), *tl);
      }
      std::pair<std::optional<T2>, List<std::pair<T1, T2>>> q =
          CHT<int, int>::template assoc_remove<T1, T2>(eqb, k, *tl);
      return std::make_pair(std::move(q.first),
                            List<std::pair<T1, T2>>::cons(
                                std::make_pair(k_, v_), std::move(q.second)));
    }
  }

  /// A vector of @p num buckets, each a fresh empty TVar.
  template <typename T1, typename T2>
  static std::vector<stm::TVar<List<std::pair<T1, T2>>>>
  mk_buckets(int64_t num) {
    std::vector<stm::TVar<List<std::pair<T1, T2>>>> buckets = {};
    uint64_t n = static_cast<uint32_t>(num);
    // Tail recursion as a loop.
    uint64_t cur_n = n;
    while (cur_n != 0) {
      buckets.push_back(stm::atomically([&] {
        return stm::newTVar<List<std::pair<T1, T2>>>(
            List<std::pair<T1, T2>>::nil());
      }));
      --cur_n;
    }
    return buckets;
  }

  /// A table with `max requested 1` buckets, storing @p eqb and @p hash.
  template <typename T1, typename T2, typename F0, typename F1>
  static CHT<T1, T2> new_hash(F0 &&eqb, F1 &&hash, int64_t requested) {
    int64_t n = std::max<int64_t>(requested, INT64_C(1));
    std::vector<stm::TVar<List<std::pair<T1, T2>>>> bs =
        CHT<int, int>::template mk_buckets<T1, T2>(n);
    bool empt = bs.empty();
    if (empt) {
      stm::TVar<List<std::pair<T1, T2>>> fb = stm::atomically([&] {
        return stm::newTVar<List<std::pair<T1, T2>>>(
            List<std::pair<T1, T2>>::nil());
      });
      std::vector<stm::TVar<List<std::pair<T1, T2>>>> v = {};
      v.push_back(fb);
      return CHT<T1, T2>{eqb, hash, std::move(v), INT64_C(1), std::move(fb)};
    }
    stm::TVar<List<std::pair<T1, T2>>> b = bs.at(INT64_C(0));
    return CHT<T1, T2>{eqb, hash, std::move(bs), n, std::move(b)};
  }
};
