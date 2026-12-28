#pragma once
/// @file
/// Crane bug (fixed), wrong code: a variable passed by reference and also moved
/// into another argument of the same call. `under`'s continuation is inlined in
/// `run`, whose `Nested` arm was r = converts(s1, run(d_, std::move(s1), n));
/// `converts` takes `s1` by const reference and reads it after the inner call
/// has moved it away. Loopify leaves this call native, in a match run where it
/// stands, and saves no frame for it; the move was planned as if a frame had
/// saved `s1`. Expected: `s1` copied into the inner call; `t` is 15.
///
/// The pieces it takes: `run` recurses natively here (without the match on
/// `call_of` it runs on Loopify's explicit stack, and is right), and its `s` is
/// passed by value (`settle` returns its argument).
///
/// qedb: `Cli/Driver.v` `run_client_at`,
/// `with_call_converts fuel now s1 o2 (run_client_at d' u fuel now s1 o2)`;
/// worked around by a rebuilt copy of `s1` made before the call
/// (`client_copy`).

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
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
};

struct CallArgMovedAndRead {
  struct client {
    List<uint64_t> stack;
    List<uint64_t> vars;
  };

  struct outcome {
    client state;
    bool failed;
  };

  static client with_stack(const client &s, const List<uint64_t> &l);

  template <typename F>
  static outcome under(const client &s, std::optional<uint64_t> o, F &&k) {
    if (o.has_value()) {
      const uint64_t &u = *o;
      outcome r = k(with_stack(s, List<uint64_t>::cons(u, s.stack)));
      return outcome{with_stack(r.state, s.stack), r.failed};
    }
    return k(s);
  }

  static outcome converts(const client &s, const outcome &r);
  static client settle(bool b, client s);
  static outcome keep(client s, bool b);

  struct call {
    // TYPES
    struct Nested {
      uint64_t a0;
      List<uint64_t> a1;
    };

    struct Plain {};

    using variant_t = std::variant<Nested, Plain>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    call() {}

    explicit call(Nested _v) : v_(std::move(_v)) {}

    explicit call(Plain _v) : v_(_v) {}

    static call nested(uint64_t a0, List<uint64_t> a1) {
      return call(Nested{a0, std::move(a1)});
    }

    static call plain() { return call(Plain{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const uint64_t &,
                                   const List<uint64_t> &>
  static P call_rect(F &&nested, P plain, const call &c) {
    if (std::holds_alternative<call::Plain>(c.v())) {
      return plain;
    }
    const auto &[n, l] = std::get<call::Nested>(c.v());
    return nested(n, l);
  }

  template <typename P, typename F>
  static P call_rec(F &&nested, P plain, const call &c) {
    return call_rect<P>(nested, std::move(plain), c);
  }

  static call call_of(const client &s, uint64_t m);
  static outcome run(uint64_t depth, client s, uint64_t m);
  static inline const uint64_t t =
      run(2,
          client{List<uint64_t>::of({1, 2, 3}), List<uint64_t>::of({4, 5, 6})},
          8)
          .state.vars.template fold_right<uint64_t>(
              [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
              UINT64_C(0));
};
