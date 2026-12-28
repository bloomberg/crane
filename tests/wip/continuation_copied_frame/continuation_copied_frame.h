#pragma once
/// @file
/// Crane (at 89848965f), native stack: `run`'s recursive call is under three
/// inlined continuations (`with_values`, `with_outputs`, `under`). With
/// `Set Crane Loopify` only the copy of the call in `with_outputs`'s `else`
/// branch becomes a step of the explicit stack; the copies in its `then`
/// branch, whose result two nested `let r := k ...` read, stay native: r =
/// converts(run(d_, s0, u)); r0 = converts(run(d_, with_stack(s0,
/// List\<uint64_t\>::cons(m_, old)), u)); And each level is large: every
/// inlined copy of the continuation has its own `client` and `outcome` locals
/// and temporaries, by value, in the one frame of `run`. sizeof(client) is 832;
/// a level takes 34,033 bytes at -O2 (58,140 at -O0), about 40 clients, and
/// `t 246` crashes at -O2 (`t 144` at -O0) with an 8 MB stack. Expected: the
/// calls in the `then` branch are steps of the explicit stack too; failing
/// that, a frame of a few clients. `t n` is 15.
///
/// A model of qedb's `Cli/Driver.v` `run_client_at` (a CALL in a procedure's
/// body, branch `ra258-s4`): six copies of the continuation, none on an
/// explicit stack, 681,968 bytes a level at -O2 with a `client_state` of 43,392
/// bytes. Written without continuations it is a loop (see
/// `wide_frame_inline_stack` for what that then costs).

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

struct ContinuationCopiedFrame {
  struct client {
    List<uint64_t> stack;
    List<uint64_t> vars;
    List<uint64_t> f0;
    List<uint64_t> f1;
    List<uint64_t> f2;
    List<uint64_t> f3;
    List<uint64_t> f4;
    List<uint64_t> f5;
    List<uint64_t> f6;
    List<uint64_t> f7;
    List<uint64_t> f8;
    List<uint64_t> f9;
    List<uint64_t> f10;
    List<uint64_t> f11;
    List<uint64_t> f12;
    List<uint64_t> f13;
    List<uint64_t> f14;
    List<uint64_t> f15;
    List<uint64_t> f16;
    List<uint64_t> f17;
    List<uint64_t> f18;
    List<uint64_t> f19;
    List<uint64_t> f20;
    List<uint64_t> f21;
    List<uint64_t> f22;
    List<uint64_t> f23;
  };

  struct outcome {
    client state;
    bool failed;
  };

  static client with_stack(const client &s, const List<uint64_t> &l);
  static client with_vars(const client &s, const List<uint64_t> &l);

  template <typename F>
  static outcome under(const client &s, std::optional<uint64_t> o, F &&k) {
    if (o.has_value()) {
      const uint64_t &u = *o;
      const List<uint64_t> &old = s.stack;
      outcome r = k(with_stack(s, List<uint64_t>::cons(u, old)));
      return outcome{with_stack(r.state, old), r.failed};
    }
    return k(s);
  }

  template <typename F>
    requires std::is_invocable_r_v<outcome, F &, uint64_t>
  static outcome with_values(const client &s, uint64_t m, F &&k) {
    auto &&_sv = s.vars;
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
      return outcome{s, true};
    } else {
      const auto &[x, _] = std::get<List<uint64_t>::Cons>(_sv.v());
      return k(x == 77 ? x : m);
    }
  }

  template <typename F>
  static outcome with_outputs(const client &s, uint64_t m, F &&k) {
    if (88 < m) {
      outcome r = k(with_vars(s, List<uint64_t>::cons(m, s.vars)));
      return outcome{with_vars(r.state, s.vars), r.failed};
    }
    return k(s);
  }

  static outcome converts(const outcome &r);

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
  static P call_rect(F &&nested, P plain0, const call &c) {
    if (std::holds_alternative<call::Plain>(c.v())) {
      return plain0;
    }
    const auto &[n, l] = std::get<call::Nested>(c.v());
    return nested(n, l);
  }

  template <typename P, typename F>
  static P call_rec(F &&nested, P plain0, const call &c) {
    return call_rect<P>(nested, std::move(plain0), c);
  }

  static call call_of(const client &s, uint64_t m);
  static outcome plain(const client &s, uint64_t m);
  static outcome run(uint64_t depth, const client &s, uint64_t m);
  [[gnu::used]] static inline const client start = client{
      List<uint64_t>::of({1, 2, 3}), List<uint64_t>::of({4, 5, 6}),
      List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
      List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
      List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
      List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
      List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
      List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
      List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
      List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil()};
  static uint64_t t(uint64_t n);
};
