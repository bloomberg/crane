#pragma once
/// @file
/// Found by Ephyra round 24 (under `CRANE_LOOPIFY_CENSUS`, which turns Loopify
/// on everywhere; `Set Crane Loopify` alone is enough). Under Loopify, a
/// non-tail recursion building a nested inductive (`mterm`, whose constructor
/// takes a `list mterm`) whose list argument holds, next to the recursive call,
/// a local fixpoint call (`h`) or a `fold_left` (`h2`). Extraction failed with
/// the anomaly "a declaration reached the printer holding a capture that runs
/// in place" (for `h2` alone, "... a stored capture"; the generator found both,
/// the second under BDE). Fixed: the TMC cell allocated the boxed `list mterm`
/// field as `std::make_shared<std::decay_t<decltype(e)>>(e)`, writing the
/// argument `e` a second time inside `decltype`, where no finishing pass
/// rewrites expressions: a lambda's capture was left undecided, a method call
/// unconverted. The cell is now allocated at the type the call building `e`
/// records (`Control_to_cpp.Tmc.build_cell_call`), with `decltype` only where
/// none is recorded.
///
/// Expected: extracts; `size (h 3) = 7`, `size (h2 3) = 10`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, A &, T1 &&>
  T1 fold_right(F0 &&f, T1 a0) const {
    const List<A> *_self = this;

    // Explicit stack for the non-tail recursion of fold_right.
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
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }
};

struct LoopifyNestedListLocalFix {
  struct mterm {
    // TYPES
    struct MLit {
      uint64_t a0;
    };

    struct MAdd {
      std::shared_ptr<mterm> a0;
      std::shared_ptr<List<mterm>> a1;
    };

    using variant_t = std::variant<MLit, MAdd>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mterm() {}

    explicit mterm(MLit _v) : v_(std::move(_v)) {}

    explicit mterm(MAdd _v) : v_(std::move(_v)) {}

    static mterm mlit(uint64_t a0) { return mterm(MLit{a0}); }

    static mterm madd(crane::shared_child_slot<mterm> a0, List<mterm> a1) {
      return mterm(
          MAdd{a0.take(), std::make_shared<List<mterm>>(std::move(a1))});
    }

    // MANIPULATORS
    ~mterm() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<MLit>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<mterm>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<MAdd>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a1.get();
            while (std::holds_alternative<List<mterm>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<mterm>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<mterm>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
              } else {
                break;
              }
            }
            _alt->a1.reset();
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

    mterm(const mterm &) = default;
    mterm &operator=(const mterm &) = default;
    mterm(mterm &&) = default;
    mterm &operator=(mterm &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F0, typename F1>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
  static P mterm_rect(F0 &&f, F1 &&f0, const mterm &m) {
    // Explicit stack for the non-tail recursion of mterm_rect.
    struct _call {
      const mterm *m;
    };

    struct _after_mterm_rect {
      std::shared_ptr<mterm> m0;
      std::shared_ptr<List<mterm>> l;
    };

    using _frame = std::variant<_call, _after_mterm_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const mterm &m = *m_ptr;
        if (std::holds_alternative<mterm::MLit>(m.v())) {
          const auto &[n] = std::get<mterm::MLit>(m.v());
          _result = f(n);
        } else {
          const auto &[m0, l] = std::get<mterm::MAdd>(m.v());
          _stack.emplace_back(_after_mterm_rect{m0, l});
          _stack.emplace_back(_call{m0.get()});
        }
      } else {
        auto [m0, l] = std::move(std::get<_after_mterm_rect>(_popped));
        _stack.pop_back();
        _result = f0(*m0, std::move(_result), *l);
      }
    }
    return _result;
  }

  template <typename P, typename F0, typename F1>
  static P mterm_rec(F0 &&f, F1 &&f0, const mterm &m) {
    return mterm_rect<P>(f, f0, m);
  }

  static mterm h(uint64_t n);
  static mterm h2(uint64_t n);
  static uint64_t size(const mterm &t);
  static inline const uint64_t result = size(h(3)) * 100 + size(h2(3));
};
