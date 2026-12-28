#pragma once
/// @file
/// Crane bug (fixed), wrong code: a local moved in one branch of an inlined
/// match and read after the match. `under` saves the stack `old`, runs its
/// continuation and puts `old` back. Its continuation, inlined in `run`,
/// matches on `p`, and the branch that recurses was r = run(d_, with_stack(st,
/// List\<uint64_t\>::cons(u, std::move(old))), m); after which both branches
/// read `old`: _tmp1 = outcome{with_stack(r.state, old), r.lines}; The outer
/// stack was then a moved-from list. Loopify leaves this call native and saves
/// no frame for it; the move was planned as if a frame had saved `old`.
/// Expected: `old` copied there, as the `depth = 0` branch does; `t` is 6.
///
/// The pieces it takes: the match on `p` inside `under`'s continuation with a
/// catch-all branch that uses `p` whole, `also` around it (without it `run`
/// runs on Loopify's explicit stack, and is right), and `st` passed by value
/// (`settle` returns its argument).
///
/// qedb: `Cli/Driver.v` `run_call_at`; worked around by an `under` in each
/// branch of the match instead of the match inside one `under`.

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

struct InlinedMatchSavedMoved {
  struct auth {
    uint64_t owner;
    List<uint64_t> stack;
  };

  struct engine {
    List<uint64_t> rows;
    auth cat;
  };

  struct outcome {
    engine state;
    List<uint64_t> lines;
  };

  struct stmt {
    // TYPES
    struct SCall {
      uint64_t a0;
      List<uint64_t> a1;
    };

    struct SOther {
      uint64_t a0;
    };

    struct SNone {};

    using variant_t = std::variant<SCall, SOther, SNone>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    stmt() {}

    explicit stmt(SCall _v) : v_(std::move(_v)) {}

    explicit stmt(SOther _v) : v_(std::move(_v)) {}

    explicit stmt(SNone _v) : v_(_v) {}

    static stmt scall(uint64_t a0, List<uint64_t> a1) {
      return stmt(SCall{a0, std::move(a1)});
    }

    static stmt sother(uint64_t a0) { return stmt(SOther{a0}); }

    static stmt snone() { return stmt(SNone{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &,
                                   const List<uint64_t> &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &>
  static P stmt_rect(F &&sCall, G &&sOther, P sNone, const stmt &s) {
    if (std::holds_alternative<stmt::SCall>(s.v())) {
      const auto &[n, l] = std::get<stmt::SCall>(s.v());
      return sCall(n, l);
    } else if (std::holds_alternative<stmt::SOther>(s.v())) {
      const auto &[n] = std::get<stmt::SOther>(s.v());
      return sOther(n);
    } else {
      return sNone;
    }
  }

  template <typename P, typename F, typename G>
  static P stmt_rec(F &&sCall, G &&sOther, P sNone, const stmt &s) {
    return stmt_rect<P>(sCall, sOther, std::move(sNone), s);
  }

  static engine with_stack(const engine &st, const List<uint64_t> &s);

  template <typename F>
  static outcome under(const engine &st, std::optional<uint64_t> o, F &&k) {
    if (o.has_value()) {
      const uint64_t &u = *o;
      List<uint64_t> old = st.cat.stack;
      outcome r = k(with_stack(st, List<uint64_t>::cons(u, old)));
      return outcome{with_stack(r.state, old), r.lines};
    }
    return k(st);
  }

  static std::optional<uint64_t> definer(const engine &st, uint64_t n);
  static stmt body(uint64_t n, const engine &st);
  static engine settle(bool b, engine st);
  static outcome other(engine st, uint64_t n);
  static outcome also(const List<uint64_t> &ks, outcome r);
  static outcome simple(engine st, const stmt &p);
  static outcome run(uint64_t depth, engine st, uint64_t n);
  static inline const uint64_t t =
      run(5, engine{
                 List<uint64_t>::cons(
                     2, List<uint64_t>::cons(5, List<uint64_t>::nil())),
                 auth{50, List<uint64_t>::of({1, 2, 3})}},
          1)
          .state.cat.stack.template fold_right<uint64_t>(
              [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
              UINT64_C(0));
};
