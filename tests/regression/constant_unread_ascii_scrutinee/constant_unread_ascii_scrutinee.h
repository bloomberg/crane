#pragma once
/// @file
/// A constant's initialiser binding a character (`char` under
/// `Mapping.AsciiChar`) only to take it apart into bits it never reads: the
/// bits are not declared, and the variable holding the character, assigned and
/// never read, was kept (`-Wunused-but-set-variable`): dead stores were dropped
/// in function bodies but not in the lambda computing a variable's initialiser.
/// Ephyra round 42. Expected: `t` is 3.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <optional>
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

template <typename I, typename A>
concept Mon = requires {
  { I::munit() } -> std::convertible_to<A>;
  { I::mop(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<A>;
};

struct ConstantUnreadAsciiScrutinee {
  template <typename T1> struct mon_list {
    static List<T1> munit() { return List<T1>::nil(); }

    static List<T1> mop(List<T1> a0, List<T1> a1) {
      return a0.app(std::move(a1));
    }
  };

  template <typename MonI, typename A>
    requires Mon<MonI, A>
  static A mconcat(const List<A> &l) {
    return l.template fold_right<A>(MonI::mop, MonI::munit());
  }

  struct term {
    // TYPES
    struct Lit {
      uint64_t a0;
    };

    struct Add {
      std::shared_ptr<term> a0;
      std::shared_ptr<term> a1;
    };

    using variant_t = std::variant<Lit, Add>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    term() {}

    explicit term(Lit _v) : v_(std::move(_v)) {}

    explicit term(Add _v) : v_(std::move(_v)) {}

    static term lit(uint64_t a0) { return term(Lit{a0}); }

    static term add(crane::shared_child_slot<term> a0,
                    crane::shared_child_slot<term> a1) {
      return term(Add{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~term() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Lit>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Add>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<term>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Add>(&_v)) {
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

    term(const term &) = default;
    term &operator=(const term &) = default;
    term(term &&) = default;
    term &operator=(term &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P term_rect(F &&lit, G &&add, const term &t0) {
    if (std::holds_alternative<term::Lit>(t0.v())) {
      const auto &[n] = std::get<term::Lit>(t0.v());
      return lit(n);
    } else {
      const auto &[t1, t2] = std::get<term::Add>(t0.v());
      return add(*t1, term_rect<P>(lit, add, *t1), *t2,
                 term_rect<P>(lit, add, *t2));
    }
  }

  template <typename P, typename F, typename G>
  static P term_rec(F &&lit, G &&add, const term &t0) {
    return term_rect<P>(lit, add, t0);
  }

  static inline const uint64_t t = []() {
    return []() {
      List<uint64_t> l;
      l = mconcat<mon_list<uint64_t>, List<uint64_t>>(
          []() -> List<List<uint64_t>> {
            return List<List<uint64_t>>::nil();
          }());
      return [&]() {
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          return List<term>::nil();
        } else {
          const auto &[_, l0] = std::get<List<uint64_t>::Cons>(l.v());
          if (std::holds_alternative<List<uint64_t>::Nil>(l0->v())) {
            return List<term>::nil();
          } else {
            return List<term>::cons(term::lit(0), List<term>::nil());
          }
        }
      }().template fold_right<uint64_t>(
          [](term, uint64_t acc) { return acc + 1; },
          UINT64_C(3));
    }();
  }();
};
