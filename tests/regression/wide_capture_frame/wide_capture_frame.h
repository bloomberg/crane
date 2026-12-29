#pragma once
/// @file
/// Crane (at 3f4c059a5), native stack: a closure that captures a wide record by
/// value is built in the native frame of the function that passes it on, and
/// stays there while the callee runs, although `crane::fn` also holds it on the
/// heap. sizeof(wide) is 832 here. A recursion that builds such a closure once
/// a level pays the record's size once a level. Bytes a level, and the deepest
/// `n` that runs, at -O2 with an 8 MB stack: `t`: `levels` captures `w`
/// (`=, w = w`) 1,521, 5,502 `u`: `w` captured once, by `step`; but `step` is a
/// `F &&` whose type is the lambda, so `=` copies the lambda, and `w` in it,
/// into the closure of every level 1,617, 5,175 `v`: the same with `step` in a
/// record, a `crane::fn` 800, 10,456 Expected: `u` like `v` (capture a function
/// parameter as a `crane::fn`, or by reference where the closure does not
/// outlive the call), and `t` without the copy that `crane::fn` then moves
/// from.
///
/// A model of qedb's `Typed/Resolve.v` `resolve_n` and `Backend/Collection.v`
/// `compile_collection`, where the record is the catalog, 12,416 bytes, copied
/// at several frames of a level. `t n`, `u n` and `v n` are `n + 4`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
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
};

struct WideCaptureFrame {
  struct wide {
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
    List<uint64_t> f24;
    List<uint64_t> f25;
  };

  struct query {
    // TYPES
    struct Leaf {
      uint64_t a0;
    };

    struct Nest {
      std::shared_ptr<query> a0;
    };

    struct Pair {
      std::shared_ptr<query> a0;
      std::shared_ptr<query> a1;
    };

    using variant_t = std::variant<Leaf, Nest, Pair>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    query() {}

    explicit query(Leaf _v) : v_(std::move(_v)) {}

    explicit query(Nest _v) : v_(std::move(_v)) {}

    explicit query(Pair _v) : v_(std::move(_v)) {}

    static query leaf(uint64_t a0) { return query(Leaf{a0}); }

    static query nest(crane::shared_child_slot<query> a0) {
      return query(Nest{a0.take()});
    }

    static query pair(crane::shared_child_slot<query> a0,
                      crane::shared_child_slot<query> a1) {
      return query(Pair{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~query() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Nest>(&v_mut())) {
        if (!(_alt->a0 && _alt->a0.use_count() == 1)) {
          return;
        }
      }
      if (auto *_alt = std::get_if<Pair>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<query>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Nest>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
        }
        if (auto *_alt = std::get_if<Pair>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
      };
      _drain(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (_cur.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          _drain(_cur->v_mut());
        }
      }
    }

    query(const query &) = default;
    query &operator=(const query &) = default;
    query(query &&) = default;
    query &operator=(query &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G, typename H>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P query_rect(F &&leaf, G &&nest0, H &&pair, const query &q) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const query *q;
    };

    struct _after_query_rect {
      std::shared_ptr<query> q0;
    };

    struct _after_first_query_rect {
      std::shared_ptr<query> q0;
      const query *q1;
    };

    struct _after_second_query_rect {
      std::shared_ptr<query> q0;
      const query *q1;
      P query_rect_result;
    };

    using _frame =
        std::variant<_call, _after_query_rect, _after_first_query_rect,
                     _after_second_query_rect>;
    P _result{};
    crane::nested_stack<_frame> _stack;
    _stack.emplace_back(_call{&q});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const query &q = *std::get<_call>(_popped).q;
        _stack.pop_back();
        if (std::holds_alternative<query::Leaf>(q.v())) {
          const auto &[n] = std::get<query::Leaf>(q.v());
          _result = leaf(n);
        } else if (std::holds_alternative<query::Nest>(q.v())) {
          const auto &[q0] = std::get<query::Nest>(q.v());
          _stack.emplace_back(_after_query_rect{q0});
          _stack.emplace_back(_call{q0.get()});
        } else {
          const auto &[q0, q1] = std::get<query::Pair>(q.v());
          _stack.emplace_back(_after_first_query_rect{q0, q1.get()});
          _stack.emplace_back(_call{q0.get()});
        }
      } else if (std::holds_alternative<_after_query_rect>(_popped)) {
        auto [q0] = std::move(std::get<_after_query_rect>(_popped));
        _stack.pop_back();
        _result = nest0(*q0, std::move(_result));
      } else if (std::holds_alternative<_after_first_query_rect>(_popped)) {
        const query &q1 = *std::get<_after_first_query_rect>(_popped).q1;
        auto [q0, _] = std::move(std::get<_after_first_query_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_query_rect{std::move(q0), &q1, std::move(_result)});
        _stack.emplace_back(_call{&q1});
      } else {
        const query &q1 = *std::get<_after_second_query_rect>(_popped).q1;
        auto [q0, _, query_rect_result] =
            std::move(std::get<_after_second_query_rect>(_popped));
        _stack.pop_back();
        _result =
            pair(*q0, std::move(query_rect_result), q1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G, typename H>
  static P query_rec(F &&leaf, G &&nest0, H &&pair, const query &q) {
    return query_rect<P>(leaf, nest0, pair, q);
  }

  template <typename F>
  static uint64_t walk(F &&rq, const wide &w, const query &q) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const query *q;
    };

    struct _after_first_walk {
      const query *b;
    };

    struct _after_second_walk {
      uint64_t walk_result;
    };

    using _frame = std::variant<_call, _after_first_walk, _after_second_walk>;
    uint64_t _result{};
    crane::nested_stack<_frame> _stack;
    _stack.emplace_back(_call{&q});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const query &q = *std::get<_call>(_popped).q;
        _stack.pop_back();
        if (std::holds_alternative<query::Leaf>(q.v())) {
          const auto &[n] = std::get<query::Leaf>(q.v());
          _result = n + w.f0.length();
        } else if (std::holds_alternative<query::Nest>(q.v())) {
          const auto &[q1] = std::get<query::Nest>(q.v());
          _result = rq(*q1) + 1;
        } else {
          const auto &[a, b] = std::get<query::Pair>(q.v());
          _stack.emplace_back(_after_first_walk{b.get()});
          _stack.emplace_back(_call{a.get()});
        }
      } else if (std::holds_alternative<_after_first_walk>(_popped)) {
        const query &b = *std::get<_after_first_walk>(_popped).b;
        _stack.pop_back();
        _stack.emplace_back(_after_second_walk{_result});
        _stack.emplace_back(_call{&b});
      } else {
        auto [walk_result] = std::move(std::get<_after_second_walk>(_popped));
        _stack.pop_back();
        _result = walk_result + _result;
      }
    }
    return _result;
  }

  static uint64_t levels(uint64_t n, const wide &w, const query &q);
  static uint64_t
  levels_by(const crane::fn<uint64_t(crane::fn<uint64_t(query)>, query)> &step,
            uint64_t n, const query &q);
  static uint64_t levels_once(uint64_t n, const wide &w, const query &q);

  struct stepper {
    crane::fn<uint64_t(crane::fn<uint64_t(query)>, query)> step_of;
  };

  static uint64_t levels_ref(const stepper &e, uint64_t n, const query &q);
  [[gnu::used]] static inline const wide start =
      wide{List<uint64_t>::of({1, 2, 3}), List<uint64_t>::nil(),
           List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
           List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
           List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
           List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
           List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
           List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
           List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
           List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil()};
  static query nest(uint64_t n, query q);
  static uint64_t t(uint64_t n);
  static uint64_t u(uint64_t n);
  static uint64_t v(uint64_t n);
};
