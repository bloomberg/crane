#pragma once
/// @file
/// Concurrent hash table built on STM and vector effects.
///
/// Flavor-independent implementation: import a flavour's vector mappings
/// (<tt>External\.Vector</tt> or <tt>External\.VectorBDE</tt>) before
/// extraction. Every
/// bucket is a TVar of <tt>Monads\.STM</tt> holding an association list, the
/// one
/// value type of the table's TVars; the vector of buckets never changes
/// once built, so a bucket is picked outside the transaction that reads
/// it. A table and its operations are polymorphic in the <tt>STM\.TVars</tt>.
/// The CHT::max function
/// needs a flavor-specific operation mapping, an
/// <tt>OperationMapping (Ref CHT\.max)</tt> calling `std::max` or `bsl::max`.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include "shared_block.h"
#include <atomic>
#include <bsl_concepts.h>
#include <bsl_cstdint.h>
#include <bsl_functional.h>
#include <bsl_iostream.h>
#include <bsl_memory.h>
#include <bsl_optional.h>
#include <bsl_stdexcept.h>
#include <bsl_string.h>
#include <bsl_type_traits.h>
#include <bsl_utility.h>
#include <bsl_variant.h>
#include <bsl_vector.h>
#include <stm_adapter.h>
#include <utility>
#include <variant>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

using namespace BloombergLP;
template <class From, class To>
concept convertible_to = bsl::is_convertible<From, To>::value;

template <class T, class U>
concept same_as = bsl::is_same<T, U>::value && bsl::is_same<U, T>::value;

template <typename t_A> struct List;
enum class TVars;

/// Polymorphic lists and some operations
template <typename t_A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    t_A d_a;
    bsl::shared_ptr<List<t_A>> d_l;
  };

  using variant_t = bsl::variant<Nil, Cons>;

private:
  // DATA
  variant_t d_v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : d_v_(_v) {}

  explicit List(Cons _v) : d_v_(bsl::move(_v)) {}

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : d_v_([&]() -> variant_t {
          if (bsl::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[d_a, d_l] =
                bsl::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> t_A {
                  if constexpr (crane_convertible<t_A, const CraneU &>) {
                    return crane_convert<t_A>(d_a);
                  } else {
                    throw bsl::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                (d_l ? bsl::make_shared<List<t_A>>(
                           crane_convert<List<t_A>>(*d_l))
                     : nullptr)};
          }
        }()) {}

  static List<t_A> nil() { return List<t_A>(Nil{}); }

  static List<t_A> cons(t_A a, List<t_A> l) {
    return List<t_A>(
        Cons{bsl::move(a), bsl::make_shared<List<t_A>>(bsl::move(l))});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> bsl::shared_ptr<List<t_A>> {
      if (auto *_alt = bsl::get_if<Cons>(&_v)) {
        if (_alt->d_l && _alt->d_l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return bsl::move(_alt->d_l);
        }
      }
      return nullptr;
    };
    bsl::shared_ptr<List<t_A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return d_v_; }

  // ACCESSORS
  const variant_t &v() const { return d_v_; }
};

/// The type a program sees: TVars holding values of a type.
enum class TVars { e_BUILD_TVARS };

template <typename K, typename V> struct CHT {
  crane::fn<bool(K, K)> cht_eqb;
  crane::fn<int64_t(K)> cht_hash;
  bsl::vector<stm::TVar<List<bsl::pair<K, V>>>> cht_buckets;
  int64_t cht_nbuckets;
  stm::TVar<List<bsl::pair<K, V>>> cht_fallback;

  /// The bucket of @p k: its hash modulo the bucket count.
  stm::TVar<List<bsl::pair<K, V>>> bucket_of(const K &k) const {
    auto _once1 = this->cht_hash(k);
    auto &&_once2 = this->cht_nbuckets;
    int64_t i = (_once2 == 0 ? _once1 : _once1 % (_once2 | (_once2 == 0)));
    return this->cht_buckets.at(i);
  }

  /// The value bound to @p k in its bucket @p b.
  bsl::optional<V> stm_get(const stm::TVar<List<bsl::pair<K, V>>> &b,
                           const K &k) const {
    List<bsl::pair<K, V>> xs = stm::readTVar(b);
    return CHT<int, int>::template assoc_lookup<K, V>(this->cht_eqb, k,
                                                      bsl::move(xs));
  }

  /// Bind @p k to @p v in its bucket @p b, replacing any old binding.
  void stm_put(const stm::TVar<List<bsl::pair<K, V>>> &b, const K &k,
               const V &v) const {
    List<bsl::pair<K, V>> xs = stm::readTVar(b);
    stm::writeTVar(b, CHT<int, int>::template assoc_insert_or_replace<K, V>(
                          this->cht_eqb, k, v, bsl::move(xs)));
  }

  /// Unbind @p k in its bucket @p b, returning its old value; writes only if
  /// @p k was bound.
  bsl::optional<V> stm_delete(const stm::TVar<List<bsl::pair<K, V>>> &b,
                              const K &k) const {
    List<bsl::pair<K, V>> xs = stm::readTVar(b);
    bsl::pair<bsl::optional<V>, List<bsl::pair<K, V>>> p =
        CHT<int, int>::template assoc_remove<K, V>(this->cht_eqb, k,
                                                   bsl::move(xs));
    auto _cs = p.first;
    if (_cs.has_value()) {
      const V &_x = *_cs;
      stm::writeTVar(b, bsl::move(p.second));
      return bsl::move(p.first);
    } else {
      return bsl::move(p.first);
    }
  }

  /// Rebind @p k to @p f of its old value in its bucket @p b, returning the
  /// new one.
  ///
  /// @tparam F2 callable for parameter @p f
  template <typename F2>
    requires bsl::is_invocable_r_v<V, F2 &, bsl::optional<V> &&>
  V stm_update(const stm::TVar<List<bsl::pair<K, V>>> &b, const K &k,
               F2 &&f) const {
    List<bsl::pair<K, V>> xs = stm::readTVar(b);
    V v = f(CHT<int, int>::template assoc_lookup<K, V>(this->cht_eqb, k, xs));
    stm::writeTVar(b, CHT<int, int>::template assoc_insert_or_replace<K, V>(
                          this->cht_eqb, k, v, bsl::move(xs)));
    return v;
  }

  /// @p k's value in its bucket @p b, or @p dflt where it is unbound.
  V stm_get_or(const stm::TVar<List<bsl::pair<K, V>>> &b, const K &k,
               const V &dflt) const {
    bsl::optional<V> v = this->stm_get(b, k);
    if (v.has_value()) {
      const V &x = *v;
      return x;
    } else {
      return dflt;
    }
  }

  /// CHT::stm_put as its own transaction.
  void put(const K &k, const V &v) const {
    stm::TVar<List<bsl::pair<K, V>>> b = this->bucket_of(k);
    return stm::atomically([&] { return this->stm_put(bsl::move(b), k, v); });
  }

  /// CHT::stm_get as its own transaction.
  bsl::optional<V> get(const K &k) const {
    stm::TVar<List<bsl::pair<K, V>>> b = this->bucket_of(k);
    return stm::atomically([&] { return this->stm_get(bsl::move(b), k); });
  }

  /// CHT::stm_delete as its own transaction.
  bsl::optional<V> hash_delete(const K &k) const {
    stm::TVar<List<bsl::pair<K, V>>> b = this->bucket_of(k);
    return stm::atomically([&] { return this->stm_delete(bsl::move(b), k); });
  }

  /// CHT::stm_update as its own transaction.
  template <typename F1> V hash_update(const K &k, F1 &&f) const {
    stm::TVar<List<bsl::pair<K, V>>> b = this->bucket_of(k);
    return stm::atomically([&] {
      return this->stm_update(bsl::move(b), k, f);
    });
  }

  /// CHT::stm_get_or as its own transaction.
  V get_or(const K &k, const V &dflt) const {
    stm::TVar<List<bsl::pair<K, V>>> b = this->bucket_of(k);
    return stm::atomically(
        [&] { return this->stm_get_or(bsl::move(b), k, dflt); });
  }

  /// The value of the first pair whose key is @p eqb-equal to @p k.
  template <typename T1, typename T2, typename F0>
  static bsl::optional<T2> assoc_lookup(F0 &&eqb, const T1 &k,
                                        const List<bsl::pair<T1, T2>> &xs) {
    if (bsl::holds_alternative<typename List<bsl::pair<T1, T2>>::Nil>(xs.v())) {
      return bsl::optional<T2>();
    } else {
      const auto &[d_a0, d_a1] =
          bsl::get<typename List<bsl::pair<T1, T2>>::Cons>(xs.v());
      const auto &[k_, v] = d_a0;
      if (eqb(k, k_)) {
        return bsl::make_optional<T2>(v);
      }
      return CHT<int, int>::template assoc_lookup<T1, T2>(eqb, k, *d_a1);
    }
  }

  /// Replace the first binding of @p k in place, or append one.
  template <typename T1, typename T2, typename F0>
  static List<bsl::pair<T1, T2>>
  assoc_insert_or_replace(F0 &&eqb, const T1 &k, const T2 &v,
                          const List<bsl::pair<T1, T2>> &xs) {
    if (bsl::holds_alternative<typename List<bsl::pair<T1, T2>>::Nil>(xs.v())) {
      return List<bsl::pair<T1, T2>>::cons(bsl::pair<T1, T2>(k, v),
                                           List<bsl::pair<T1, T2>>::nil());
    } else {
      const auto &[d_a0, d_a1] =
          bsl::get<typename List<bsl::pair<T1, T2>>::Cons>(xs.v());
      const auto &[k_, v_] = d_a0;
      if (eqb(k, k_)) {
        return List<bsl::pair<T1, T2>>::cons(bsl::pair<T1, T2>(k, v), *d_a1);
      }
      return List<bsl::pair<T1, T2>>::cons(
          bsl::pair<T1, T2>(k_, v_),
          CHT<int, int>::template assoc_insert_or_replace<T1, T2>(eqb, k, v,
                                                                  *d_a1));
    }
  }

  /// Remove the first binding of @p k, returning its value and the rest.
  template <typename T1, typename T2, typename F0>
  static bsl::pair<bsl::optional<T2>, List<bsl::pair<T1, T2>>>
  assoc_remove(F0 &&eqb, const T1 &k, const List<bsl::pair<T1, T2>> &xs) {
    if (bsl::holds_alternative<typename List<bsl::pair<T1, T2>>::Nil>(xs.v())) {
      return bsl::pair<bsl::optional<T2>, List<bsl::pair<T1, T2>>>(
          bsl::optional<T2>(), xs);
    } else {
      const auto &[d_a0, d_a1] =
          bsl::get<typename List<bsl::pair<T1, T2>>::Cons>(xs.v());
      const auto &[k_, v_] = d_a0;
      if (eqb(k, k_)) {
        return bsl::pair<bsl::optional<T2>, List<bsl::pair<T1, T2>>>(
            bsl::make_optional<T2>(v_), *d_a1);
      }
      bsl::pair<bsl::optional<T2>, List<bsl::pair<T1, T2>>> q =
          CHT<int, int>::template assoc_remove<T1, T2>(eqb, k, *d_a1);
      return bsl::pair<bsl::optional<T2>, List<bsl::pair<T1, T2>>>(
          bsl::move(q.first),
          List<bsl::pair<T1, T2>>::cons(bsl::pair<T1, T2>(k_, v_),
                                        bsl::move(q.second)));
    }
  }

  /// A vector of @p num buckets, each a fresh empty TVar.
  template <typename T1, typename T2>
  static bsl::vector<stm::TVar<List<bsl::pair<T1, T2>>>>
  mk_buckets(int64_t num) {
    bsl::vector<stm::TVar<List<bsl::pair<T1, T2>>>> buckets = {};
    unsigned int _lc1_n = static_cast<uint32_t>(num);
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    unsigned int _lc1_loop_n = _lc1_n;
    while (true) {
      if (_lc1_loop_n <= 0) {
        return buckets;
      }
      unsigned int n_ = _lc1_loop_n - 1;
      buckets.push_back(stm::atomically([&] {
        return stm::newTVar<List<bsl::pair<T1, T2>>>(
            List<bsl::pair<T1, T2>>::nil());
      }));
      _lc1_loop_n = n_;
    }
  }

  /// A table with `max requested 1` buckets, storing @p eqb and @p hash.
  template <typename T1, typename T2, typename F0, typename F1>
  static CHT<T1, T2> new_hash(F0 &&eqb, F1 &&hash, int64_t requested) {
    int64_t n = bsl::max<int64_t>(requested, INT64_C(1));
    bsl::vector<stm::TVar<List<bsl::pair<T1, T2>>>> bs =
        CHT<int, int>::template mk_buckets<T1, T2>(n);
    bool empt = bs.empty();
    if (empt) {
      stm::TVar<List<bsl::pair<T1, T2>>> fb = stm::atomically([&] {
        return stm::newTVar<List<bsl::pair<T1, T2>>>(
            List<bsl::pair<T1, T2>>::nil());
      });
      bsl::vector<stm::TVar<List<bsl::pair<T1, T2>>>> v = {};
      v.push_back(fb);
      return CHT<T1, T2>{eqb, hash, bsl::move(v), INT64_C(1), bsl::move(fb)};
    }
    stm::TVar<List<bsl::pair<T1, T2>>> b = bs.at(INT64_C(0));
    return CHT<T1, T2>{eqb, hash, bsl::move(bs), n, bsl::move(b)};
  }
};
