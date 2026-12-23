#pragma once
/// @file
/// Under `Mapping.NatGMP`, `ST` arrays whose sizes and indices are computed: a
/// `mpz_class` variable is read as an integer as it is (`i.get_ui()`), an
/// expression, of which GMP makes a template with no such member, once
/// constructed (`mpz_class(i * 2).get_ui()`); read, written, swapped and read
/// back as a list. Next to `st_array_size_gmp`. Expected: compiles;
/// `t1 = 1576`, `t2 = 6393`.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <gmpxx.h>
#include <memory>
#include <span>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

/// Polymorphic lists and some operations.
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }
};

struct ST {
  /// The elements of @p arr below position @p i, in order, in front of @p acc:
  /// read from position `i - 1` down, each consed on, so the loop builds the
  /// list in place.
  template <typename A>
  static List<A> read_below(std::span<const A> arr, const mpz_class &i,
                            const List<A> &acc);
  /// A snapshot of the elements, in order; later writes do not change it.
  template <typename A> static List<A> array_to_list(std::span<const A> arr);
};

struct StArrayIndexGmp {
  /// An index that is an expression, of which GMP makes a template.
  static mpz_class reads(const mpz_class &n, const mpz_class &i);
  static void fill(std::span<mpz_class> a, const mpz_class &k);
  static inline const mpz_class t1 = reads((5_mpz), (2_mpz));
  static inline const mpz_class t2 = []() {
    std::shared_ptr<std::vector<mpz_class>> a =
        std::make_shared<std::vector<mpz_class>>(6uz, (0_mpz));
    fill(*a, (6_mpz));
    std::swap((*a)[0uz], (*a)[mpz_class((2_mpz) + (3_mpz)).get_ui()]);
    List<mpz_class> l = ST::array_to_list<mpz_class>(*a);
    return l.template fold_left<mpz_class>(
        [](const mpz_class &s, const mpz_class &x) -> mpz_class {
          return (s * (3_mpz)) + x;
        },
        (0_mpz));
  }();
};

template <typename A>
List<A> ST::read_below(std::span<const A> arr, const mpz_class &i,
                       const List<A> &acc) {
  List<A> cur_acc = acc;
  mpz_class cur_i = i;
  while (cur_i > 0) {
    mpz_class i_ = cur_i - 1;
    cur_acc = List<A>::cons(arr[i_.get_ui()], std::move(cur_acc));
    cur_i = std::move(i_);
  }
  return cur_acc;
}

template <typename A> List<A> ST::array_to_list(std::span<const A> arr) {
  mpz_class n = static_cast<mpz_class>(arr.size());
  return read_below<A>(arr, n, List<A>::nil());
}
