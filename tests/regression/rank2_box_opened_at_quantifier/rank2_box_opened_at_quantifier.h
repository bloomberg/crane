#pragma once
/// @file
/// A value held at the box -- a Church numeral bound by a lambda that a rank-3
/// parameter erases (`k : church -> nat`), a transformation passed to one
/// (`k : (forall X, ...) -> nat`) -- passed where its quantifier is expected:
/// eta-expanded into a generic lambda over `X` whose body applies the box.
/// Fixed: the coercion from the box's arrows to the quantifier's body was
/// dropped when the application was made canonical, so the box was called with
/// `crane::fn<X(X)>` and `X` arguments it does not take, and returned a
/// `crane::obj` where `X` is wanted. Now each argument enters the box
/// (`crane_erase_fn`) and the result leaves it (`crane_any_cast<X>`,
/// `crane_convert<std::optional<X>>`).

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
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
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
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
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
          }
        }()) {}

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

  std::optional<A> hd_error() const {
    if (std::holds_alternative<Nil>(this->v())) {
      return std::optional<A>();
    }
    const auto &[x, _] = std::get<Cons>(this->v());
    return std::make_optional<A>(x);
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

struct Rank2BoxOpenedAtQuantifier {
  using church =
      crane::fn<crane::obj(crane::fn<crane::obj(crane::obj)>, crane::obj)>;

  template <typename X, typename F> static X c_zero(F &&, X x) { return x; }

  template <typename X, typename F>
    requires std::is_invocable_r_v<X, F &, X> &&
             std::is_invocable_r_v<X, F &, const X &>
  static X c_two(F &&f, const X &x) {
    return f(f(x));
  }

  template <typename X, typename F, typename G>
    requires std::is_invocable_r_v<X, G &, X>
  static X c_succ(F &&c, G &&f, const X &x) {
    return f(c(std::type_identity<X>{}, f, x));
  }

  template <typename F> static uint64_t c_nat(F &&c) {
    return c(
        std::type_identity<uint64_t>{},
        [](uint64_t x) { return x + 1; },
        UINT64_C(0));
  }

  template <typename F> static uint64_t app(F &&k) {
    return k([](auto &&a0, const auto &a1)
                  -> decltype(auto) {
                   return c_two<crane::obj>(std::forward<decltype(a0)>(a0),
                                            crane_convert<crane::obj>(a1));
                 });
  }

  static inline const uint64_t t_1 = []() {
    return app([](const church &c) {
      return c_nat([=, c = c]<typename X>(
          std::type_identity<X>, const std::type_identity_t<crane::fn<X(X)>> &x,
          const std::type_identity_t<X> &x0) -> X {
        return crane_any_cast<X>(
            c(crane_erase_fn<crane::obj>(x), crane::obj(x0)));
      });
    });
  }();
  static inline const uint64_t t_2 = []() {
    return app([](const church &c) {
      return c_nat([=, c = c]<typename X>(
          std::type_identity<X>, const std::type_identity_t<crane::fn<X(X)>> &x,
          const std::type_identity_t<X> &x0) -> X {
        return c_succ<X>(
            [=, c = c]<typename X_1>(
                std::type_identity<X_1>,
                const std::type_identity_t<crane::fn<X_1(X_1)>> &x1,
                const std::type_identity_t<X_1> &x2) -> X_1 {
              return crane_any_cast<X_1>(
                  c(crane_erase_fn<crane::obj>(x1), crane::obj(x2)));
            },
            x,
            x0);
      }) *
             10 +
             c_nat([=, c = c]<typename X>(
                 std::type_identity<X>,
                 const std::type_identity_t<crane::fn<X(X)>> &x,
                 const std::type_identity_t<X> &x0) -> X {
               return crane_any_cast<X>(
                   c(crane_erase_fn<crane::obj>(x), crane::obj(x0)));
             });
    });
  }();

  template <typename X> static std::optional<X> nt3(const List<X> &a) {
    auto &&_sv = a.rev();
    if (std::holds_alternative<typename List<X>::Nil>(_sv.v())) {
      return std::optional<X>();
    } else {
      const auto &[x, _] = std::get<typename List<X>::Cons>(_sv.v());
      return std::make_optional<X>(x);
    }
  }

  template <typename F> static uint64_t use(F &&h) {
    return [&]() -> uint64_t {
      auto _cs = h(List<uint64_t>::of({2, 3, 4}));
      if (_cs.has_value()) {
        const uint64_t &n = *_cs;
        return n;
      }
      return 0;
    }() + [&]() -> uint64_t {
      auto _cs1 = h(List<bool>::cons(true, List<bool>::nil()));
      if (_cs1.has_value()) {
        const bool &b = *_cs1;
        if (b) {
          return 10;
        }
        return 0;
      }
      return 0;
    }();
  }

  template <typename F> static uint64_t rank3(F &&k) {
    return k([](const auto &a0) -> std::optional<crane::obj> {
      return nt3<crane::obj>(crane_convert<List<crane::obj>>(a0));
    }) *
           7 +
           k([](const List<crane::obj> &_x) { return _x.hd_error(); });
  }

  static inline const uint64_t t_3 = []() {
    return rank3([](const auto &h) {
      return use([=]<typename X>(const List<X> &x) -> std::optional<X> {
        return crane_convert<std::optional<X>>(
            h(crane_convert<List<crane::obj>>(x)));
      }) +
             1;
    });
  }();
};
