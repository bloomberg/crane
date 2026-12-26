#pragma once
/// @file
/// A variable passed where a quantifier is expected, whose type is not known to
/// be one: the binder of a lambda given to a polymorphic function
/// (`fun (h : forall X, ...) => use h` passed to `app1`, `fold_left`, `map`),
/// its type solved by the function's other argument or left open. The variable
/// is eta-expanded into a type abstraction, `fun X => h X`. Fixed: the
/// expansion applied `h` to `X` as to an erased argument, and unifying the
/// result with the quantifier's body solved a variable bound outside the
/// abstraction to the abstraction's own: the instantiation of `app1` read
/// `__type -> list ^1 -> list ^1`, a quantified variable bound by nothing
/// (CRANE_CHECK_IR: quantifier scope). The variable is now at the box: its type
/// is unified with the quantifier's boxed view first.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <stdexcept>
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

  template <typename U>
  explicit List(crane::source_node<List<U>> _node)
      : v_([&](const List<U> &_other) -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  List(const List<U> &_other) : List(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](List<A> &_to, const List<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename List<U>::Cons>(&_from.v())) {
            if (_src->l) {
              std::get<Cons>(_to.v_mut())
                  .l = std::make_shared<List<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Cons>(_to.v_mut()).l, _src->l);
            }
          }
        });
  }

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

  List<A> rev() const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_rev {
      A x;
    };

    using _frame = std::variant<_call, _after_rev>;
    List<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = List<A>::nil();
        } else {
          const auto &[x, l_] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_rev{x});
          _stack.emplace_back(_call{l_.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_rev>(_popped));
        _stack.pop_back();
        _result = _result.app(List<A>::cons(x, List<A>::nil()));
      }
    }
    return _result;
  }

  List<A> tl() const {
    if (std::holds_alternative<Nil>(this->v())) {
      return List<A>::nil();
    }
    const auto &[_, l_] = std::get<Cons>(this->v());
    return *l_;
  }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct Rank2BoxVariableAtQuantifier {
  template <typename X> static List<X> nt3(const List<X> &l) { return l.tl(); }

  template <typename F> static uint64_t use(F &&h) {
    return h(List<uint64_t>::of({2, 3, 2})).length() +
           h(List<bool>::cons(true,
                              List<bool>::cons(false,
                                               List<bool>::nil())))
               .length();
  }

  template <typename A, typename F>
    requires std::is_invocable_r_v<uint64_t, F &, const A &>
  static uint64_t app1(F &&f, const A &x) {
    return f(x);
  }

  static inline const uint64_t t_direct =
      use([]<typename X>(const List<X> &x) -> List<X> { return nt3<X>(x); });
  static inline const uint64_t t_1 = []() {
    return app1<crane::fn<List<crane::obj>(List<crane::obj>)>>(
        [](const auto &h) {
          return use(
              [=]<typename X>(const List<X> &x) -> List<X> {
                return crane_convert<List<X>>(
                    h(crane_convert<List<crane::obj>>(x)));
              });
        },
        [](auto &&a0)
             -> decltype(auto) {
              return nt3<crane::obj>(std::forward<decltype(a0)>(a0));
            });
  }();
  static inline const uint64_t t_2 = []() {
    return List<crane::fn<List<crane::obj>(List<crane::obj>)>>::cons(
        [](auto &&a0)
             -> decltype(auto) {
              return nt3<crane::obj>(std::forward<decltype(a0)>(a0));
            },
        List<crane::fn<List<crane::obj>(List<crane::obj>)>>::cons(
                [](const List<crane::obj> &_x) { return _x.rev(); },
                List<crane::fn<List<crane::obj>(List<crane::obj>)>>::nil()))
        .template fold_left<uint64_t>(
            [](uint64_t acc, const auto &h) {
              return acc * 5 +
                     use([=]<typename X>(const List<X> &x) -> List<X> {
                       return crane_convert<List<X>>(
                           h(crane_convert<List<crane::obj>>(x)));
                     });
            },
            UINT64_C(1));
  }();
};
