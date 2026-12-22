#pragma once
/// @file
/// Under `SharedVariant` alone, `f` is a member function of `d` that builds its
/// cell front to back and puts the list field `b` in it twice: each is held in
/// a `crane::shared_box`, as the field is declared. The type `e` comes first so
/// that `f` is a member function. Expected: `t = 21`.

#include "crane_variant.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <cstddef>
#include <cstdint>
#include <optional>
#include <type_traits>
#include <utility>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    crane::shared_box<List<A>> l;
  };

  using variant_t = crane::shared_variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, List<A> l) {
    return List<A>(
        Cons{std::move(a), crane::shared_box<List<A>>::make(std::move(l))});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = crane::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

struct SharedMethodFieldKeptTwice {
  struct e {
    // TYPES
    struct E0 {};

    struct F {
      uint64_t a0;
    };

    using variant_t = crane::shared_variant<E0, F>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    e() {}

    explicit e(E0 _v) : v_(_v) {}

    explicit e(F _v) : v_(std::move(_v)) {}

    static e e0() { return e(E0{}); }

    static e f(uint64_t a0) { return e(F{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename G> P e_rec(P e0, G &&f0) const {
      return this->template e_rect<P>(std::move(e0), f0);
    }

    template <typename P, typename G>
      requires std::is_invocable_r_v<P, G &, const uint64_t &>
    P e_rect(P e0, G &&f0) const {
      if (crane::holds_alternative<E0>(this->v())) {
        return e0;
      }
      const auto &[n] = crane::get<F>(this->v());
      return f0(n);
    }
  };

  struct d {
    // TYPES
    struct K {};

    struct L {
      crane::shared_box<List<d>> a0;
      crane::shared_box<List<d>> a1;
      crane::shared_box<d> a2;
    };

    using variant_t = crane::shared_variant<K, L>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    d() {}

    explicit d(K _v) : v_(_v) {}

    explicit d(L _v) : v_(std::move(_v)) {}

    static d k() { return d(K{}); }

    static d l(List<d> a0, List<d> a1, d a2) {
      return d(L{crane::shared_box<List<d>>::make(std::move(a0)),
                 crane::shared_box<List<d>>::make(std::move(a1)),
                 crane::shared_box<d>::make(std::move(a2))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    d f() const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<d> _root{};
      crane::shared_box<d> *_write = nullptr;
      const d *cur = this;
      while (const auto *l = crane::get_if<L>(&cur->v())) {
        const auto &[_, b, c] = *l;
        auto _cell =
            L(crane::shared_box<List<d>>::make(List<d>::cons(d::k(), *b)),
              crane::shared_box<List<d>>::make(*b), nullptr);
        d &_node =
            _write ? *(*_write = crane::shared_box<d>::make(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &crane::get<L>(_node.v_mut()).a2;
        cur = c.get();
      }
      auto _value = d::k();
      (_write ? *(*_write = crane::shared_box<d>::make(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }

    template <typename P, typename F> P d_rec(P k, F &&l) const {
      return this->template d_rect<P>(std::move(k), l);
    }

    template <typename P, typename F> P d_rect(P k, F &&l) const {
      const d *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const d *_self;
      };

      struct _after_d_rect {
        crane::shared_box<List<d>> l0;
        crane::shared_box<List<d>> l1;
        crane::shared_box<d> d1;
      };

      using _frame = std::variant<_call, _after_d_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (crane::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          if (crane::holds_alternative<K>(_self->v())) {
            _result = k;
          } else {
            const auto &[l0, l1, d1] = crane::get<L>(_self->v());
            _stack.emplace_back(_after_d_rect{l0, l1, d1});
            _stack.emplace_back(_call{d1.get()});
          }
        } else {
          auto [l0, l1, d1] = std::move(crane::get<_after_d_rect>(_popped));
          _stack.pop_back();
          _result = l(*l0, *l1, *d1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static inline const uint64_t t = []() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto k = crane::immortal(
        d::l(List<d>::nil(), List<d>::cons(d::k(), List<d>::nil()), d::k()));
    auto &&_sv = k.f();
    if (crane::holds_alternative<d::K>(_sv.v())) {
      return UINT64_C(0);
    } else {
      const auto &[a, b, _] = crane::get<d::L>(_sv.v());
      return a->length() * UINT64_C(10) + b->length();
    }
  }();
};
