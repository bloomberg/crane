#pragma once
/// @file
/// Crane bug: compile error, "no viable conversion from
/// 'shared_ptr\<List\<d\>\>' to 'crane::shared_box\<List\<d\>\>'". Under
/// `Loopify` and `SharedVariant`, `f` rebuilds a cell front to back; the
/// `list d` field `a` is kept in the new cell and read by a closure in it. The
/// cell boxes the field with `std::make_shared` where `SharedVariant` stores a
/// `crane::shared_box`:
/// std::make_shared\<std::decay_t\<decltype(a_value)\>\>(a_value) With the
/// closure alone, with `list nat` in place of `list d`, or without
/// `SharedVariant`, it compiles. Found by cranefuzz round 55 (FZ_ADT).
/// Expected: compiles; `t = 15`.

#include "crane_variant.h"
#include "fn.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <cstddef>
#include <cstdint>
#include <optional>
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

struct LoopifySharedFieldKeptAndCaptured {
  struct d {
    // TYPES
    struct K0 {};

    struct K3 {
      crane::shared_box<List<d>> a0;
      crane::shared_box<d> a1;
      crane::fn<uint64_t(uint64_t)> a2;
    };

    using variant_t = crane::shared_variant<K0, K3>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    d() {}

    explicit d(K0 _v) : v_(_v) {}

    explicit d(K3 _v) : v_(std::move(_v)) {}

    static d k0() { return d(K0{}); }

    static d k3(List<d> a0, d a1, crane::fn<uint64_t(uint64_t)> a2) {
      return d(K3{crane::shared_box<List<d>>::make(std::move(a0)),
                  crane::shared_box<d>::make(std::move(a1)), std::move(a2)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F> static P d_rect(P k0, F &&k3, const d &d0) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const d *d0;
    };

    struct _after_d_rect {
      crane::shared_box<List<d>> l;
      crane::shared_box<d> d1;
      crane::fn<uint64_t(uint64_t)> n;
    };

    using _frame = std::variant<_call, _after_d_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&d0});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (crane::holds_alternative<_call>(_popped)) {
        const d &d0 = *crane::get<_call>(_popped).d0;
        _stack.pop_back();
        if (crane::holds_alternative<d::K0>(d0.v())) {
          _result = k0;
        } else {
          const auto &[l, d1, n] = crane::get<d::K3>(d0.v());
          _stack.emplace_back(_after_d_rect{l, d1, n});
          _stack.emplace_back(_call{d1.get()});
        }
      } else {
        auto [l, d1, n] = std::move(crane::get<_after_d_rect>(_popped));
        _stack.pop_back();
        _result = k3(*l, *d1, std::move(_result), n);
      }
    }
    return _result;
  }

  template <typename P, typename F> static P d_rec(P k0, F &&k3, const d &d0) {
    return d_rect<P>(std::move(k0), k3, d0);
  }

  static d f(const d &t0);
  static inline const uint64_t t = []() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto k =
        crane::immortal(List<d>::cons(d::k0(), List<d>::nil()));
    auto &&_sv = f(d::k3(k, d::k0(), [](uint64_t x) { return x + 1; }));
    if (crane::holds_alternative<d::K0>(_sv.v())) {
      return UINT64_C(5);
    } else {
      const auto &[a, _, c] = crane::get<d::K3>(_sv.v());
      return a->length() * UINT64_C(10) + c(UINT64_C(4));
    }
  }();
};
