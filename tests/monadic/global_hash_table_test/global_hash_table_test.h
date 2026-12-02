#pragma once
/// @file
/// `STHashTable` in the store of a whole program: every operation on tables
/// from `nat` to `nat`, including growth past the initial size, delete then
/// reinsert, and `alter`, in a store that holds a `nat` counter beside the
/// tables. The programs are checked in the model (`ST.run_global_dependent`)
/// and in C++ (`ST.run_global_cpp`).

#include "crane_fn.h"
#include "small_vector.h"
#include <algorithm>
#include <atomic>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <span>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

/// The value types of the program's store: code `0` holds buckets, code `1`
/// table states, every other code `nat`s. The states mention the arrays, so the
/// store depends on the `Refs`.
using store = crane::obj;
/// Keys: a hash, and an equality that equal keys hash alike under.
template <typename I, typename A>
concept Hashable = requires {
  { I::hash(std::declval<A>()) } -> std::convertible_to<uint64_t>;
  { I::eqb(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<bool>;
};
template <typename A> struct List;

struct ListDef {
  /// seq computes the sequence of @p len contiguous integers that starts at
  /// @p start. For instance, `seq 2 3` is `2::3::4::nil`.
  static List<uint64_t> seq(uint64_t start, uint64_t len);
};

struct GlobalHashTableTest {
  /// growth, its store run in place.
  static std::pair<std::pair<std::pair<uint64_t, std::optional<uint64_t>>,
                             std::optional<uint64_t>>,
                   List<std::pair<uint64_t, uint64_t>>> growth(uint64_t n);
  /// delete_reinsert, its store run in place.
  static std::pair<
      std::pair<
          std::pair<std::pair<std::optional<uint64_t>, uint64_t>, uint64_t>,
          std::optional<uint64_t>>,
      uint64_t> delete_reinsert();
  /// counts, its store run in place.
  static std::pair<uint64_t, List<std::pair<uint64_t, uint64_t>>>
  counts(const List<uint64_t> &xs);
  /// fold_iter, its store run in place.
  static std::pair<std::pair<uint64_t, uint64_t>,
                   List<std::pair<uint64_t, uint64_t>>>
  fold_iter(const List<std::pair<uint64_t, uint64_t>> &kvs);
  /// distinct_and_size, its store run in place.
  static std::pair<uint64_t, uint64_t>
  distinct_and_size(const List<uint64_t> &xs);
};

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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
          }
        }()) {}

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

  template <typename T1> List<T1> concat() const {
    const List<A> *_self = this;

    // Explicit stack for the non-tail recursion of concat.
    struct _call {
      const List<A> *_self;
    };

    struct _after_concat {
      List<T1> x;
    };

    using _frame = std::variant<_call, _after_concat>;
    List<T1> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<List<T1>>::Nil>(_sv.v())) {
          _result = List<T1>::nil();
        } else {
          const auto &[x, l0] =
              std::get<typename List<List<T1>>::Cons>(_sv.v());
          _stack.emplace_back(_after_concat{x});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_concat>(_popped));
        _stack.pop_back();
        _result = x.app(std::move(_result));
      }
    }
    return _result;
  }

  /// Concatenation of two lists
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(a, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur = l1.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

/// One bucket: the entries whose keys share a bucket, at most one per key.
template <typename K, typename A> using bucket = List<std::pair<K, A>>;

struct HashTableDefs {
  /// The bucket of @p k among @p n buckets; @p n is never `0`.
  template <typename HashableI, typename K>
    requires Hashable<HashableI, K>
  static uint64_t index(const K &k, uint64_t n);
  /// The value bound to @p k in @p b, if any.
  template <typename HashableI, typename K, typename A>
    requires Hashable<HashableI, K>
  static std::optional<A> bucket_find(const K &k,
                                      const List<std::pair<K, A>> &b);
  /// @p b without the entry for @p k.
  template <typename HashableI, typename K, typename A>
    requires Hashable<HashableI, K>
  static bucket<K, A> bucket_remove(const K &k, const List<std::pair<K, A>> &b);
  /// @p b with @p k bound to what @p o says: `Some v` binds it to `v`, `None`
  /// unbinds it.
  template <typename HashableI, typename K, typename A>
    requires Hashable<HashableI, K>
  static bucket<K, A> bucket_put(const K &k, const std::optional<A> &o,
                                 const List<std::pair<K, A>> &b);
  /// Whether @p o holds a value.
  template <typename A> static bool present(const std::optional<A> &o);
  /// The number of buckets of a table that `new` makes.
  static constexpr uint64_t default_capacity = 8;
};

/// A natural number is its own hash.
struct hashable_nat {
  constexpr static uint64_t hash(uint64_t n) { return n; }

  constexpr static bool eqb(uint64_t a0, uint64_t a1) { return a0 == a1; }
};

static_assert(Hashable<hashable_nat, uint64_t>);

struct ST {
  /// The elements of @p arr below position @p i, in order, in front of @p acc:
  /// read from position `i - 1` down, each consed on, so the loop builds the
  /// list in place.
  template <typename A>
  static List<A> read_below(std::span<const A> arr, uint64_t i,
                            const List<A> &acc);
  /// A snapshot of the elements, in order; later writes do not change it.
  template <typename A> static List<A> array_to_list(std::span<const A> arr);
  /// Left fold of a monadic step over a list, threading an accumulator: the
  /// shape of an imperative `for` loop. Written as a `Fixpoint` because the
  /// equivalent `foldM` does not extract well.
  template <typename A, typename B, typename F2>
  static B for_each_with(const List<A> &xs, const B &v, F2 &&f);
};

/// A table's mutable part: its bucket array, the array's size, and the number
/// of entries.
template <typename K, typename A> struct state {
  std::shared_ptr<std::vector<bucket<K, A>>> buckets;
  uint64_t capacity;
  uint64_t count;

  // ACCESSORS
  template <typename CraneU0, typename CraneU1>
  operator state<CraneU0, CraneU1>() const {
    return {std::shared_ptr<std::vector<bucket<CraneU0, CraneU1>>>(buckets),
            capacity, count};
  }
};

/// A table from `K` to `A`: a reference to its state, whose state is replaced
/// when the table grows.
template <typename K, typename A> struct t {
  std::shared_ptr<state<K, A>> cell;

  // ACCESSORS
  template <typename CraneU0, typename CraneU1>
  operator t<CraneU0, CraneU1>() const {
    return {std::shared_ptr<state<CraneU0, CraneU1>>(cell)};
  }
};

struct STHashTable {
  /// An empty table of @p n buckets (at least one).
  template <typename K, typename A> static t<K, A> new_sized(uint64_t n);
  /// An empty table of `default_capacity` buckets.
  template <typename K, typename A> static t<K, A> new_();
  /// The number of entries.
  template <typename K, typename A> static uint64_t size(const t<K, A> &tbl);
  /// The value bound to @p k, if any.
  template <typename HashableI, typename K, typename A>
    requires Hashable<HashableI, K>
  static std::optional<A> lookup(const t<K, A> &tbl, const K &k);
  /// Prepend `(k, v)` to its bucket in @p arr, of @p cap buckets.
  template <typename HashableI, typename K, typename A>
    requires Hashable<HashableI, K>
  static void place(std::span<List<std::pair<K, A>>> arr, uint64_t cap,
                    const K &k, const A &v);
  /// Move every entry of @p s into an array of twice as many buckets, and make
  /// that the table's state.
  template <typename HashableI, typename K, typename A>
    requires Hashable<HashableI, K>
  static void grow(const t<K, A> &tbl, const state<K, A> &s);
  /// Record @p n entries in @p s, growing once they outnumber the buckets.
  template <typename HashableI, typename K, typename A>
    requires Hashable<HashableI, K>
  static void set_count(const t<K, A> &tbl, const state<K, A> &s, uint64_t n);
  /// Rebind @p k by @p f: @p f sees the current value, if any, and returns the
  /// new one, `None` to unbind. One read and one write of @p k's bucket, then
  /// the count is fixed.
  ///
  /// @tparam F2 callable for parameter @p f
  template <typename HashableI, typename K, typename A, typename F2>
    requires Hashable<HashableI, K> &&
             std::is_invocable_r_v<std::optional<A>, F2 &, std::optional<A> &>
  static void alter(const t<K, A> &tbl, const K &k, F2 &&f);
  /// Bind @p k to @p v, replacing any earlier binding.
  template <typename HashableI, typename K, typename A>
    requires Hashable<HashableI, K>
  static void insert(const t<K, A> &tbl, const K &k, const A &v);
  /// Unbind @p k; nothing happens if it is unbound.
  template <typename HashableI, typename K, typename A>
    requires Hashable<HashableI, K>
  static void delete_(const t<K, A> &tbl, const K &k);
  /// Fold a monadic step over the entries, in an unspecified order.
  template <typename K, typename A, typename B>
  static B fold(std::type_identity_t<crane::fn<B(B, K, A)>> f, const B &z,
                const t<K, A> &tbl);
  /// Run @p f on every entry, in an unspecified order.
  template <typename K, typename A>
  static void iter(const std::type_identity_t<crane::fn<void(K, A)>> &f,
                   const t<K, A> &tbl);
  /// The entries, in an unspecified order.
  template <typename K, typename A>
  static List<std::pair<K, A>> to_list(const t<K, A> &tbl);
  /// A new table holding @p kvs; a later binding of a key wins.
  template <typename HashableI, typename K, typename A>
    requires Hashable<HashableI, K>
  static t<K, A> of_list(const List<std::pair<K, A>> &kvs);
};

/// Binds `k` to `k * k` for every `k` of @p ks.
void insert_squares(t<uint64_t, uint64_t> tbl, const List<uint64_t> &ks);
/// @p n squares in a table of two buckets, which grows past them: the size, two
/// lookups and the entries.
std::pair<std::pair<std::pair<uint64_t, std::optional<uint64_t>>,
                    std::optional<uint64_t>>,
          List<std::pair<uint64_t, uint64_t>>> growth(uint64_t n);
/// Delete `2`, delete it again, then reinsert it: the lookups and sizes after
/// each step.
std::pair<
    std::pair<std::pair<std::pair<std::optional<uint64_t>, uint64_t>, uint64_t>,
              std::optional<uint64_t>>,
    uint64_t> delete_reinsert();
/// Counts one more occurrence of @p k.
void bump(const t<uint64_t, uint64_t> &tbl, uint64_t k);
/// The occurrences of each element of @p xs, counted by `alter`; then `alter`
/// unbinds `0`.
std::pair<uint64_t, List<std::pair<uint64_t, uint64_t>>>
counts(const List<uint64_t> &xs);
/// `of_list` (a later binding wins), the sum of the values by `fold`, and a
/// copy with every value doubled by `iter`.
std::pair<std::pair<uint64_t, uint64_t>, List<std::pair<uint64_t, uint64_t>>>
fold_iter(const List<std::pair<uint64_t, uint64_t>> &kvs);
/// A table and a counter share the store: the occurrences of @p xs counted in
/// the table, the new keys in the counter.
std::pair<uint64_t, uint64_t> distinct_and_size(const List<uint64_t> &xs);

template <typename HashableI, typename K>
  requires Hashable<HashableI, K>
uint64_t HashTableDefs::index(const K &k, uint64_t n) {
  auto _once1 = HashableI::hash(k);
  return n != 0 ? _once1 % n : _once1;
}

template <typename HashableI, typename K, typename A>
  requires Hashable<HashableI, K>
std::optional<A> HashTableDefs::bucket_find(const K &k,
                                            const List<std::pair<K, A>> &b) {
  if (std::holds_alternative<typename List<std::pair<K, A>>::Nil>(b.v())) {
    return std::optional<A>();
  } else {
    const auto &[p, rest] =
        std::get<typename List<std::pair<K, A>>::Cons>(b.v());
    const auto &[k_, v] = p;
    if (HashableI::eqb(k, k_)) {
      return std::make_optional<A>(v);
    }
    return bucket_find<HashableI, K, A>(k, *rest);
  }
}

template <typename HashableI, typename K, typename A>
  requires Hashable<HashableI, K>
bucket<K, A> HashTableDefs::bucket_remove(const K &k,
                                          const List<std::pair<K, A>> &b) {
  if (std::holds_alternative<typename List<std::pair<K, A>>::Nil>(b.v())) {
    return List<std::pair<K, A>>::nil();
  } else {
    const auto &[p, rest] =
        std::get<typename List<std::pair<K, A>>::Cons>(b.v());
    const auto &[k_, v] = p;
    if (HashableI::eqb(k, k_)) {
      return *rest;
    }
    return List<std::pair<K, A>>::cons(std::make_pair(k_, v),
                                       bucket_remove<HashableI, K, A>(k,
                                                                      *rest));
  }
}

template <typename HashableI, typename K, typename A>
  requires Hashable<HashableI, K>
bucket<K, A> HashTableDefs::bucket_put(const K &k, const std::optional<A> &o,
                                       const List<std::pair<K, A>> &b) {
  if (o.has_value()) {
    const A &v = *o;
    return List<std::pair<K, A>>::cons(std::make_pair(k, v),
                                       bucket_remove<HashableI, K, A>(k, b));
  }
  return bucket_remove<HashableI, K, A>(k, b);
}

template <typename A> bool HashTableDefs::present(const std::optional<A> &o) {
  if (o.has_value()) {
    return true;
  }
  return false;
}

template <typename A>
List<A> ST::read_below(std::span<const A> arr, uint64_t i, const List<A> &acc) {
  // Tail recursion as a loop.
  List<A> cur_acc = acc;
  while (i != 0) {
    uint64_t i_ = i - 1;
    cur_acc = List<A>::cons(arr[i_], std::move(cur_acc));
    i = i_;
  }
  return cur_acc;
}

template <typename A> List<A> ST::array_to_list(std::span<const A> arr) {
  uint64_t n = static_cast<uint64_t>(arr.size());
  return read_below<A>(arr, n, List<A>::nil());
}

template <typename A, typename B, typename F2>
B ST::for_each_with(const List<A> &xs, const B &v, F2 &&f) {
  if (std::holds_alternative<typename List<A>::Nil>(xs.v())) {
    return v;
  } else {
    const auto &[h, t0] = std::get<typename List<A>::Cons>(xs.v());
    return for_each_with<A, B>(*t0, f(v, h), f);
  }
}

template <typename K, typename A> t<K, A> STHashTable::new_sized(uint64_t n) {
  uint64_t cap = std::max(n, UINT64_C(1));
  std::shared_ptr<std::vector<List<std::pair<K, A>>>> arr =
      std::make_shared<std::vector<List<std::pair<K, A>>>>(
          static_cast<std::size_t>(cap), List<std::pair<K, A>>::nil());
  std::shared_ptr<state<K, A>> r = std::make_shared<state<K, A>>(
      state<K, A>{std::move(arr), cap, UINT64_C(0)});
  return t<K, A>{std::move(r)};
}

template <typename K, typename A> t<K, A> STHashTable::new_() {
  return new_sized<K, A>(HashTableDefs::default_capacity);
}

template <typename K, typename A>
uint64_t STHashTable::size(const t<K, A> &tbl) {
  return tbl.cell->count;
}

template <typename HashableI, typename K, typename A>
  requires Hashable<HashableI, K>
std::optional<A> STHashTable::lookup(const t<K, A> &tbl, const K &k) {
  state<K, A> s = *tbl.cell;
  return HashTableDefs::bucket_find<HashableI, K, A>(
      k, (*s.buckets)[HashTableDefs::index<HashableI, K>(k, s.capacity)]);
}

template <typename HashableI, typename K, typename A>
  requires Hashable<HashableI, K>
void STHashTable::place(std::span<List<std::pair<K, A>>> arr, uint64_t cap,
                        const K &k, const A &v) {
  uint64_t i = HashTableDefs::index<HashableI, K>(k, cap);
  arr[i] = List<std::pair<K, A>>::cons(std::make_pair(k, v), arr[i]);
}

template <typename HashableI, typename K, typename A>
  requires Hashable<HashableI, K>
void STHashTable::grow(const t<K, A> &tbl, const state<K, A> &s) {
  uint64_t cap = UINT64_C(2) * s.capacity;
  std::shared_ptr<std::vector<List<std::pair<K, A>>>> arr =
      std::make_shared<std::vector<List<std::pair<K, A>>>>(
          static_cast<std::size_t>(cap), List<std::pair<K, A>>::nil());
  List<List<std::pair<K, A>>> bs = ST::array_to_list<bucket<K, A>>(*s.buckets);
  ST::for_each_with<bucket<K, A>, std::monostate>(
      bs, std::monostate{},
      [=](std::monostate, const List<std::pair<K, A>> &b) {
        return ST::for_each_with<std::pair<K, A>, std::monostate>(
            b, std::monostate{},
            [=, arr = arr](std::monostate, const std::pair<K, A> &kv) {
              place<HashableI, K, A>(*arr, cap, kv.first, kv.second);
              return std::monostate{};
            });
      });
  *tbl.cell = state<K, A>{std::move(arr), cap, s.count};
}

template <typename HashableI, typename K, typename A>
  requires Hashable<HashableI, K>
void STHashTable::set_count(const t<K, A> &tbl, const state<K, A> &s,
                            uint64_t n) {
  state<K, A> s_ = state<K, A>{s.buckets, s.capacity, n};
  if (s.capacity < n) {
    grow<HashableI, K, A>(tbl, s_);
  } else {
    *tbl.cell = std::move(s_);
  }
}

template <typename HashableI, typename K, typename A, typename F2>
  requires Hashable<HashableI, K> &&
           std::is_invocable_r_v<std::optional<A>, F2 &, std::optional<A> &>
void STHashTable::alter(const t<K, A> &tbl, const K &k, F2 &&f) {
  state<K, A> s = *tbl.cell;
  uint64_t i = HashTableDefs::index<HashableI, K>(k, s.capacity);
  List<std::pair<K, A>> b = (*s.buckets)[i];
  std::optional<A> old = HashTableDefs::bucket_find<HashableI, K, A>(k, b);
  std::optional<A> upd = f(old);
  (*s.buckets)[i] = HashTableDefs::bucket_put<HashableI, K, A>(k, upd, b);
  if (HashTableDefs::present<A>(old)) {
    if (HashTableDefs::present<A>(upd)) {
      return;
    }
    set_count<HashableI, K, A>(tbl, s,
                               std::sub_sat<uint64_t>(s.count, UINT64_C(1)));
  } else if (HashTableDefs::present<A>(upd)) {
    set_count<HashableI, K, A>(tbl, s, s.count + 1);
  }
}

template <typename HashableI, typename K, typename A>
  requires Hashable<HashableI, K>
void STHashTable::insert(const t<K, A> &tbl, const K &k, const A &v) {
  alter<HashableI, K, A>(
      tbl, k,
      [=, v = v](std::optional<A>) { return std::make_optional<A>(v); });
}

template <typename HashableI, typename K, typename A>
  requires Hashable<HashableI, K>
void STHashTable::delete_(const t<K, A> &tbl, const K &k) {
  alter<HashableI, K, A>(tbl, k,
                         [](std::optional<A>) { return std::optional<A>(); });
}

template <typename K, typename A, typename B>
B STHashTable::fold(std::type_identity_t<crane::fn<B(B, K, A)>> f, const B &z,
                    const t<K, A> &tbl) {
  List<List<std::pair<K, A>>> bs =
      ST::array_to_list<bucket<K, A>>(*tbl.cell->buckets);
  return ST::for_each_with<bucket<K, A>, B>(
      bs, z,
      [=, f = std::move(f)](const B &acc, const List<std::pair<K, A>> &b) {
        return ST::for_each_with<std::pair<K, A>, B>(
            b, acc, [=, f = f](const B &acc_, const std::pair<K, A> &kv) {
              return f(acc_, kv.first, kv.second);
            });
      });
}

template <typename K, typename A>
void STHashTable::iter(const std::type_identity_t<crane::fn<void(K, A)>> &f,
                       const t<K, A> &tbl) {
  fold<K, A, std::monostate>(
      [=, f = f](std::monostate, const K &x, const A &x0) {
        f(x, x0);
        return std::monostate{};
      },
      std::monostate{},
      tbl);
}

template <typename K, typename A>
List<std::pair<K, A>> STHashTable::to_list(const t<K, A> &tbl) {
  List<List<std::pair<K, A>>> bs =
      ST::array_to_list<bucket<K, A>>(*tbl.cell->buckets);
  return bs.template concat<std::pair<K, A>>();
}

template <typename HashableI, typename K, typename A>
  requires Hashable<HashableI, K>
t<K, A> STHashTable::of_list(const List<std::pair<K, A>> &kvs) {
  t<K, A> tbl = new_<K, A>();
  ST::for_each_with<std::pair<K, A>, std::monostate>(
      kvs, std::monostate{}, [=](std::monostate, const std::pair<K, A> &kv) {
        insert<HashableI, K, A>(tbl, kv.first, kv.second);
        return std::monostate{};
      });
  return tbl;
}
