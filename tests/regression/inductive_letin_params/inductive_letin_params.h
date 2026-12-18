#pragma once
/// @file
/// Inductives whose parameter context has let-in parameters. A let-in parameter
/// binds a de Bruijn index in the constructors' types like any other, but is
/// not a parameter the inductive is applied to, so the type variables of the
/// fields after it are found by de Bruijn level over all the parameter
/// declarations, let-ins included.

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
};

struct InductiveLetinParams {
  /// A let-in between two type parameters, used by a field.
  template <typename A, typename B> struct tri {
    // DATA
    A a0;
    B a1;
    List<A> a2;

    // ACCESSORS
    tri<A, B> clone() const { return {a0, a1, a2}; }

    template <typename U0, typename U1>
      requires crane_convertible<U0, const A &> &&
               crane_convertible<U1, const B &>
    operator tri<U0, U1>() const {
      return {[&]() -> U0 {
                if constexpr (crane_convertible<U0, const A &>) {
                  return crane_convert<U0>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }(),
              [&]() -> U1 {
                if constexpr (crane_convertible<U1, const B &>) {
                  return crane_convert<U1>(a1);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }(),
              crane_convert<List<U0>>(a2)};
    }

    // CREATORS
    static tri<A, B> tri0(A a0, B a1, List<A> a2) {
      return {std::move(a0), std::move(a1), std::move(a2)};
    }

    List<A> tri_rest() const {
      const auto &[_, _, l] = *this;
      return l;
    }

    B tri_second() const {
      const auto &[_, b, _] = *this;
      return b;
    }

    A tri_first() const {
      const auto &[a, _, _] = *this;
      return a;
    }

    template <typename T1, typename F> T1 tri_rec(F &&tri0) const {
      return this->template tri_rect<T1>(tri0);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &, const B &,
                                     const List<A> &>
    T1 tri_rect(F &&tri0) const {
      const auto &[a, b, l] = *this;
      return tri0(a, b, l);
    }
  };

  static inline const tri<uint64_t, bool> sample =
      tri<uint64_t, bool>::tri0(7, true, List<uint64_t>::of({1, 2, 3}));
  static inline const uint64_t sample_sum =
      sample.tri_rest().template fold_left<uint64_t>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          sample.tri_first());

  /// A let-in after the type parameters, in a recursive inductive.
  template <typename A, typename B> struct tagged {
    // TYPES
    struct Tnil {};

    struct Tcons {
      std::pair<A, B> a0;
      std::shared_ptr<tagged<A, B>> a1;
    };

    using variant_t = std::variant<Tnil, Tcons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tagged() {}

    explicit tagged(Tnil _v) : v_(_v) {}

    explicit tagged(Tcons _v) : v_(std::move(_v)) {}

    template <typename U0, typename U1>
      requires crane_convertible<A, const U0 &> &&
               crane_convertible<B, const U1 &>
    tagged(const tagged<U0, U1> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename tagged<U0, U1>::Tnil>(
                    _other.v())) {
              return Tnil{};
            } else {
              const auto &[a0, a1] =
                  std::get<typename tagged<U0, U1>::Tcons>(_other.v());
              return Tcons{std::pair<A, B>(a0),
                           a1 ? std::make_shared<tagged<A, B>>(
                                    crane_convert<tagged<A, B>>(*a1))
                              : nullptr};
            }
          }()) {}

    static tagged<A, B> tnil() { return tagged<A, B>(Tnil{}); }

    static tagged<A, B> tcons(std::pair<A, B> a0,
                              crane::shared_child_slot<tagged<A, B>> a1) {
      return tagged<A, B>(Tcons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~tagged() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<tagged<A, B>> {
        if (auto *_alt = std::get_if<Tcons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<tagged<A, B>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    tagged(const tagged &) = default;
    tagged &operator=(const tagged &) = default;
    tagged(tagged &&) = default;
    tagged &operator=(tagged &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    List<B> tagged_seconds() const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<List<B>> _root{};
      std::shared_ptr<List<B>> *_write = nullptr;
      const tagged<A, B> *cur = this;
      while (const auto *t = std::get_if<Tcons>(&cur->v())) {
        const auto &[p, rest] = *t;
        auto _cell = typename List<B>::Cons(p.second, nullptr);
        List<B> &_node =
            _write ? *(*_write = std::make_shared<List<B>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<B>::Cons>(_node.v_mut()).l;
        cur = rest.get();
      }
      auto _value = List<B>::nil();
      (_write ? *(*_write = std::make_shared<List<B>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }

    List<A> tagged_firsts() const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<List<A>> _root{};
      std::shared_ptr<List<A>> *_write = nullptr;
      const tagged<A, B> *cur = this;
      while (const auto *t = std::get_if<Tcons>(&cur->v())) {
        const auto &[p, rest] = *t;
        auto _cell = typename List<A>::Cons(p.first, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur = rest.get();
      }
      auto _value = List<A>::nil();
      (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }

    template <typename T1, typename F> T1 tagged_rec(T1 tnil, F &&tcons) const {
      return this->template tagged_rect<T1>(std::move(tnil), tcons);
    }

    template <typename T1, typename F>
    T1 tagged_rect(T1 tnil, F &&tcons) const {
      const tagged<A, B> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tagged<A, B> *_self;
      };

      struct _after_tagged_rect {
        std::pair<A, B> p;
        std::shared_ptr<tagged<A, B>> t0;
      };

      using _frame = std::variant<_call, _after_tagged_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Tnil>(_self->v())) {
            _result = tnil;
          } else {
            const auto &[p, t0] = std::get<Tcons>(_self->v());
            _stack.emplace_back(_after_tagged_rect{p, t0});
            _stack.emplace_back(_call{t0.get()});
          }
        } else {
          auto [p, t0] = std::move(std::get<_after_tagged_rect>(_popped));
          _stack.pop_back();
          _result = tcons(p, *t0, std::move(_result));
        }
      }
      return _result;
    }
  };

  static inline const tagged<uint64_t, bool> sample_tagged =
      tagged<uint64_t, bool>::tcons(
          std::make_pair(UINT64_C(1), true),
          tagged<uint64_t, bool>::tcons(std::make_pair(UINT64_C(2), false),
                                        tagged<uint64_t, bool>::tnil()));

  /// A let-in parameter before an index the constructor binds: the field
  /// `x : T` reads its type through the binder of `T`, found by de Bruijn level
  /// past the parameter context, the let-in counted.
  struct wrap {
    // DATA
    crane::obj t;

    // ACCESSORS
    wrap clone() const { return {t}; }

    // CREATORS
    static wrap wrap0(crane::obj t) { return {std::move(t)}; }

    template <typename T> T unwrap() const {
      const auto &[x] = *this;
      return crane_any_cast<T>(x);
    }

    template <typename P, typename T, typename F> P wrap_rec(F &&wrap0) const {
      return this->template wrap_rect<P, T>(wrap0);
    }

    template <typename P, typename T, typename F> P wrap_rect(F &&wrap0) const {
      const auto &[t] = *this;
      return crane_any_cast<P>(crane_call_erased(wrap0, crane_any_cast<T>(t)));
    }
  };

  static inline const wrap sample_wrap = wrap::wrap0(UINT64_C(5));
  static inline const uint64_t unwrapped =
      crane::any_cast<const uint64_t>(sample_wrap.template unwrap<uint64_t>());
};
