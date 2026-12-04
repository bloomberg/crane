#pragma once
/// @file
/// Under `Mapping.ZGMP` the folded lambda in `total` was
/// `[](const List<mpz_class> &l, const mpz_class &w) { return mpz_class(l.length()) + w; }`,
/// with no declared return type, so it returned GMP's expression template,
/// which referred to the temporary `mpz_class(l.length())` destroyed when the
/// lambda returned: `m` came out 12246729888 at -O0 and 6 at -O2. Found by
/// qedb's differential tests (join column positions came out wrong); the
/// lambda-return sibling of `auto_expression_template_gmp`. A lambda returning
/// a mapping's text that computes a plain value (an operation's `ReturnValue`,
/// or a constructor's build, as `NatGMP`'s `S`) of a type whose copies
/// duplicate the value (`mpz_class`, `std::string`) is now declared at the
/// value's type. The other definitions are the same deduction reached
/// otherwise: a lambda given to `map`, to a function of this module, an
/// eta-expanded partial application, a constructor passed as a function, and
/// the `NGMP` and `NatGMP` operations.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <gmpxx.h>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <type_traits>
#include <utility>
#include <variant>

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

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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
    requires std::is_invocable_r_v<T1, F &, A &, T1 &&>
  T1 fold_right(F &&f, T1 a0) const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_fold_right {
      A b;
    };

    using _frame = std::variant<_call, _after_fold_right>;
    T1 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_fold_right{b});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [b] = std::move(std::get<_after_fold_right>(_popped));
        _stack.pop_back();
        _result = f(b, std::move(_result));
      }
    }
    return _result;
  }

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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &>
  List<T1> map(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      auto _cell = typename List<T1>::Cons(f(a), nullptr);
      List<T1> &_node =
          _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
      cur = l0.get();
    }
    auto _value = List<T1>::nil();
    (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  mpz_class length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    mpz_class _result = (0_mpz);
    while (_pending != 0) {
      _result = mpz_class(std::move(_result)) + 1;
      --_pending;
    }
    return _result;
  }
};

struct LambdaReturnsExpressionTemplateGmp {
  static mpz_class total(const List<List<mpz_class>> &ls);
  static inline const mpz_class m = total(List<List<mpz_class>>::cons(
      List<mpz_class>::cons(
          (1_mpz), List<mpz_class>::cons((2_mpz), List<mpz_class>::nil())),
      List<List<mpz_class>>::cons(
          List<mpz_class>::cons(
              (1_mpz), List<mpz_class>::cons((2_mpz), List<mpz_class>::nil())),
          List<List<mpz_class>>::nil())));
  static List<mpz_class> bumped(const List<mpz_class> &ns);
  static inline const mpz_class bumped_sum =
      bumped(List<mpz_class>::cons(
          (3_mpz),
          List<mpz_class>::cons((4_mpz),
                                List<mpz_class>::nil())))
          .template fold_left<mpz_class>(
              [](mpz_class _x0, mpz_class _x1) -> mpz_class {
                return _x0 + _x1;
              },
              (0_mpz));
  static List<mpz_class> plus1(const List<mpz_class> &l);
  static inline const mpz_class plus1_sum =
      plus1(List<mpz_class>::cons(
          (3_mpz),
          List<mpz_class>::cons((4_mpz),
                                List<mpz_class>::nil())))
          .template fold_left<mpz_class>(
              [](mpz_class _x0, mpz_class _x1) -> mpz_class {
                return _x0 + _x1;
              },
              (0_mpz));

  template <typename F>
    requires std::is_invocable_r_v<mpz_class, F &, const mpz_class &>
  static mpz_class compose(F &&f, const mpz_class &n) {
    return f(n) + (1_mpz);
  }

  static mpz_class viaf(const mpz_class &n);
  static mpz_class ntotal(const List<List<mpz_class>> &ls);
  static inline const mpz_class nm = ntotal(List<List<mpz_class>>::cons(
      List<mpz_class>::of({(1_mpz), (2_mpz), (3_mpz)}),
      List<List<mpz_class>>::cons(
          List<mpz_class>::cons((1_mpz), List<mpz_class>::nil()),
          List<List<mpz_class>>::nil())));
  static List<mpz_class> succs(const List<mpz_class> &ns);
  static inline const mpz_class succs_sum =
      succs(List<mpz_class>::cons(
          (3_mpz),
          List<mpz_class>::cons((4_mpz),
                                List<mpz_class>::nil())))
          .template fold_left<mpz_class>(
              [](mpz_class _x0, mpz_class _x1) -> mpz_class {
                return _x0 + _x1;
              },
              (0_mpz));
  static mpz_class nattotal(const List<List<mpz_class>> &ls);
  static inline const mpz_class natm = nattotal(List<List<mpz_class>>::cons(
      List<mpz_class>::cons(
          (1_mpz), List<mpz_class>::cons((2_mpz), List<mpz_class>::nil())),
      List<List<mpz_class>>::cons(
          List<mpz_class>::of({(1_mpz), (2_mpz), (3_mpz)}),
          List<List<mpz_class>>::nil())));
};
