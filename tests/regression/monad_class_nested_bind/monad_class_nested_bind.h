#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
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
    requires crane_convertible<A, const U &>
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

  /// `flat_map`.
  template <typename T1, typename F>
    requires std::is_invocable_r_v<List<T1>, F &, A &>
  List<T1> flat_map(F &&f) const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_flat_map {
      A x;
    };

    using _frame = std::variant<_call, _after_flat_map>;
    List<T1> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = List<T1>::nil();
        } else {
          const auto &[x, l0] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_flat_map{x});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_flat_map>(_popped));
        _stack.pop_back();
        _result = f(x).app(std::move(_result));
      }
    }
    return _result;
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

/// A monad class whose `MonadClassNestedBind::bind` is polymorphic in both type
/// arguments boxes and unboxes inconsistently across nested binds.
template <typename I>
concept Monad = requires {
  typename I::template M<crane::obj>;
  {
    I::template ret<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
  {
    I::template bind<crane::obj, crane::obj>(
        std::declval<typename I::template M<crane::obj>>(),
        std::declval<crane::fn<typename I::template M<crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template M<crane::obj>>;
};

struct MonadClassNestedBind {
  template <Monad MonadI, typename A>
  static typename MonadI::template M<A> ret(const A &x) {
    return MonadI::template ret<A>(x);
  }

  template <Monad MonadI, typename A, typename B, typename F>
  static typename MonadI::template M<B> bind(typename MonadI::template M<A> x,
                                             F &&x0) {
    return MonadI::template bind<A, B>(std::move(x), x0);
  }

  struct MOption {
    template <typename A0> using M = std::optional<A0>;

    template <typename A0> static std::optional<A0> ret(A0 x) {
      return std::make_optional<A0>(std::move(x));
    }

    template <typename A0, typename A1>
    static std::optional<A1> bind(std::optional<A0> m,
                                  crane::fn<std::optional<A1>(A0)> f) {
      if (m.has_value()) {
        const A0 &x = *m;
        return f(x);
      }
      return std::optional<A1>();
    }
  };

  static_assert(Monad<MOption>);

  struct MList {
    template <typename A0> using M = List<A0>;

    template <typename A0> static List<A0> ret(A0 x) {
      return List<A0>::cons(std::move(x), List<A0>::nil());
    }

    template <typename A0, typename A1>
    static List<A1> bind(List<A0> m, crane::fn<List<A1>(A0)> f) {
      return m.template flat_map<A1>(std::move(f));
    }
  };

  static_assert(Monad<MList>);

  template <Monad MonadI>
  static typename MonadI::template M<List<uint64_t>> chain(uint64_t x) {
    return MonadI::template bind<uint64_t, List<uint64_t>>(
        MonadI::template ret<uint64_t>(x), [](uint64_t n) {
          return MonadI::template bind<uint64_t, List<uint64_t>>(
              MonadI::template ret<uint64_t>(n + 1), [=](uint64_t m) {
                return MonadI::template ret<List<uint64_t>>(
                    List<uint64_t>::cons(
                        n, List<uint64_t>::cons(m, List<uint64_t>::nil())));
              });
        });
  }

  static inline const uint64_t total = []() -> uint64_t {
    auto _cs = chain<MOption>(1);
    if (_cs.has_value()) {
      const List<uint64_t> &l = *_cs;
      return l.length();
    } else {
      return 0;
    }
  }() + chain<MList>(2).length();
};
