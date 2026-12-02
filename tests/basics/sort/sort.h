#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct Compare_dec {
  static bool le_gt_dec(uint64_t n, uint64_t m);
  static bool le_dec(uint64_t n, uint64_t m);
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

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }
};

struct Sort {
  template <typename A, typename P, typename F0, typename F2, typename F3>
  static P div_conq(F0 &&splitF, P x, F2 &&x0, F3 &&x1, const List<A> &ls) {
    bool s = UINT64_C(2) <= ls.length();
    if (s) {
      return x1(ls, div_conq<A, P>(splitF, x, x0, x1, splitF(ls).first),
                div_conq<A, P>(splitF, x, x0, x1, splitF(ls).second));
    }
    if (std::holds_alternative<typename List<A>::Nil>(ls.v())) {
      return x;
    } else {
      const auto &[a, _] = std::get<typename List<A>::Cons>(ls.v());
      return x0(a);
    }
  }

  template <typename A>
  static std::pair<List<A>, List<A>> split(const List<A> &ls) {
    if (std::holds_alternative<typename List<A>::Nil>(ls.v())) {
      return std::make_pair(List<A>::nil(), List<A>::nil());
    } else {
      const auto &[h1, l] = std::get<typename List<A>::Cons>(ls.v());
      auto &&_sv0 = *l;
      if (std::holds_alternative<typename List<A>::Nil>(_sv0.v())) {
        return std::make_pair(List<A>::cons(h1, List<A>::nil()),
                              List<A>::nil());
      } else {
        const auto &[h2, ls_] = std::get<typename List<A>::Cons>(_sv0.v());
        auto [ls1, ls2] = split<A>(*ls_);
        return std::make_pair(List<A>::cons(h1, std::move(ls1)),
                              List<A>::cons(h2, std::move(ls2)));
      }
    }
  }

  template <typename A, typename P, typename F1, typename F2>
  static P div_conq_split(P x, F1 &&x0, F2 &&x1, const List<A> &ls) {
    return div_conq<A, P>(split<A>, std::move(x), x0, x1, ls);
  }

  template <typename A, typename P, typename F1, typename F2, typename F3>
    requires std::is_invocable_r_v<P, F1 &, const A &> &&
             std::is_invocable_r_v<P, F2 &, const A &, const A &>
  static P div_conq_pair(P x, F1 &&x0, F2 &&x1, F3 &&x2, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return x;
    } else {
      const auto &[a, l0] = std::get<typename List<A>::Cons>(l.v());
      auto &&_sv0 = *l0;
      if (std::holds_alternative<typename List<A>::Nil>(_sv0.v())) {
        return x0(a);
      } else {
        const auto &[a0, l1] = std::get<typename List<A>::Cons>(_sv0.v());
        return x2(a, a0, *l1, x1(a, a0),
                  div_conq_pair<A, P>(std::move(x), x0, x1, x2, *l1));
      }
    }
  }

  template <typename A, typename F0>
  static std::pair<List<A>, List<A>> split_pivot(F0 &&le_dec0, const A &pivot,
                                                 const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return std::make_pair(List<A>::nil(), List<A>::nil());
    } else {
      const auto &[a, l_] = std::get<typename List<A>::Cons>(l.v());
      auto [l1, l2] = split_pivot<A>(le_dec0, pivot, *l_);
      return le_dec0(a, pivot)
          ? std::make_pair(List<A>::cons(a, std::move(l1)), std::move(l2))
          : std::make_pair(std::move(l1), List<A>::cons(a, std::move(l2)));
    }
  }

  template <typename A, typename P, typename F0, typename F2>
  static P div_conq_pivot(F0 &&le_dec0, P x, F2 &&x0, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return x;
    } else {
      const auto &[a, l0] = std::get<typename List<A>::Cons>(l.v());
      return x0(a, *l0,
                div_conq_pivot<A, P>(le_dec0, x, x0,
                                     split_pivot<A>(le_dec0, a, *l0).first),
                div_conq_pivot<A, P>(le_dec0, x, x0,
                                     split_pivot<A>(le_dec0, a, *l0).second));
    }
  }

  static List<uint64_t> sort_cons_prog(uint64_t a, const List<uint64_t> &_x,
                                       const List<uint64_t> &l_);
  static List<uint64_t> isort(const List<uint64_t> &l);
  static List<uint64_t> merge(List<uint64_t> l1, const List<uint64_t> &l2);
  static List<uint64_t> merge_prog(const List<uint64_t> &_x, List<uint64_t> l1,
                                   const List<uint64_t> &l2);
  static List<uint64_t> msort(const List<uint64_t> &ls);
  static List<uint64_t>
  pair_merge_prog(uint64_t _x, uint64_t _x0, const List<uint64_t> &_x1,
                  const List<uint64_t> &l_, List<uint64_t> l_0);
  static List<uint64_t> psort(const List<uint64_t> &l);
  static List<uint64_t> qsort(const List<uint64_t> &l);
};
