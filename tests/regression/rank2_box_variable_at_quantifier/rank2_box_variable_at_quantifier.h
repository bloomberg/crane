#pragma once
/// @file
/// A variable passed where a quantifier is expected, whose type is not
/// known to be one: the binder of a lambda given to a polymorphic function
/// (<tt>fun (h : forall X, \.\.\.) =\> use h</tt> passed to `app1`,
/// `fold_left`,
/// `map`), its type solved by the function's other argument or left open.
/// The variable is eta-expanded into a type abstraction, `fun X => h X`.
/// Fixed: the expansion applied `h` to `X` as to an erased argument, and
/// unifying the result with the quantifier's body solved a variable bound
/// outside the abstraction to the abstraction's own: the instantiation of
/// `app1` read `__type -> list ^1 -> list ^1`, a quantified variable bound
/// by nothing (CRANE_CHECK_IR: quantifier scope).  The variable is now at
/// the box: its type is unified with the quantifier's boxed view first.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

template <typename A> struct List;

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
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const List<A> *_loop_self = this;
    T1 _loop_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return _loop_a0;
      } else {
        const auto &[a1, a2] = std::get<typename List<A>::Cons>(_sv.v());
        _loop_self = crane_raw(a2);
        _loop_a0 = f(std::move(_loop_a0), a1);
      }
    }
  }

  List<A> rev() const {
    const List<A> *_self = this;

    // Explicit stack replaces the non-tail recursion of rev: _call frames are
    // pending calls, _after frames resume a caller.
    struct _call {
      const List<A> *_self;
    };

    struct _after_rev_in_Cons {
      A a0;
    };

    using _frame = std::variant<_call, _after_rev_in_Cons>;
    List<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<A> *_self = _f._self;
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = List<A>::nil();
        } else {
          const auto &[a0, a1] = std::get<typename List<A>::Cons>(_sv.v());
          _stack.emplace_back(_after_rev_in_Cons{a0});
          _stack.emplace_back(_call{crane_raw(a1)});
        }
      } else {
        auto _f = std::move(std::get<_after_rev_in_Cons>(_popped));
        _stack.pop_back();
        auto a0 = std::move(_f.a0);
        _result = _result.app(List<A>::cons(a0, List<A>::nil()));
      }
    }
    return _result;
  }

  List<A> tl() const {
    if (std::holds_alternative<typename List<A>::Nil>(this->v())) {
      return List<A>::nil();
    } else {
      const auto &[_, a1] = std::get<typename List<A>::Cons>(this->v());
      return *a1;
    }
  }

  uint64_t length() const {
    const List<A> *_self = this;

    // Explicit stack replaces the non-tail recursion of length: _call frames
    // are pending calls, _after frames resume a caller.
    struct _call {
      const List<A> *_self;
    };

    struct _after_length_in_Cons {};

    using _frame = std::variant<_call, _after_length_in_Cons>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<A> *_self = _f._self;
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = 0;
        } else {
          const auto &[_, a1] = std::get<typename List<A>::Cons>(_sv.v());
          _stack.emplace_back(_after_length_in_Cons{});
          _stack.emplace_back(_call{crane_raw(a1)});
        }
      } else {
        auto _f = std::move(std::get<_after_length_in_Cons>(_popped));
        _stack.pop_back();
        _result = (_result + 1);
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
    const List<A> *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0, a1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(a0, nullptr);
        List<A> &_node =
            (_write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        _loop_self = crane_raw(a1);
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct Rank2BoxVariableAtQuantifier {
  template <typename T1> static List<T1> nt3(const List<T1> &x0_) {
    return x0_.tl();
  }

  template <typename F0> static uint64_t use(F0 &&h) {
    return h(List<uint64_t>::cons(
        UINT64_C(2), List<uint64_t>::cons(
                         UINT64_C(3), List<uint64_t>::cons(
                                          UINT64_C(2),
                                          List<uint64_t>::nil()))))
               .length() +
           h(List<bool>::cons(true,
                              List<bool>::cons(false,
                                               List<bool>::nil())))
               .length();
  }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, const T1 &>
  static uint64_t app1(F0 &&f, const T1 &x0_) {
    return f(x0_);
  }

  static inline const uint64_t t_1 = []() {
    return app1<crane::fn<List<crane::obj>(List<crane::obj>)>>(
        [](const auto &h) {
          return use([=]<typename X>(const List<X> &x0_) -> List<X> {
            return crane_convert<List<X>>(h(x0_));
          });
        },
        [](auto &&a0) -> decltype(auto) {
          return nt3<crane::obj>(std::forward<decltype(a0)>(a0));
        });
  }();
  static inline const uint64_t t_2 = []() {
    return List<crane::fn<List<crane::obj>(List<crane::obj>)>>::cons(
        [](auto &&a0) -> decltype(auto) {
          return nt3<crane::obj>(std::forward<decltype(a0)>(a0));
        },
        List<crane::fn<List<crane::obj>(List<crane::obj>)>>::cons(
            [](const List<crane::obj> &_x) { return _x.rev(); },
            List<crane::fn<List<crane::obj>(List<crane::obj>)>>::nil()))
               .template fold_left<uint64_t>(
        [](uint64_t acc, const auto &h) {
          return acc * 5 + use([=]<typename X>(const List<X> &x0_) -> List<X> {
            return crane_convert<List<X>>(h(x0_));
          });
        },
        UINT64_C(1));
  }();
};
