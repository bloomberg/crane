#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

/// KNOWN BUG: use-after-free in a loopified *non-tail* recursive function.
///
/// `walk` is not tail recursive, so loopification builds an explicit frame
/// stack. Within one `_Enter` frame, the two list parameters again get
/// different representations:
///
/// struct _Enter { const lst *acc; lst l; uint64_t n; };
///
/// `acc` is a raw pointer (it is always passed a sub-field), `l` is owned by
/// value (it is sometimes given a freshly built value). The recursive call
/// pushes
///
/// _stack.emplace_back(_Enter{ crane_raw(a1), // points INTO this frame's l
/// lst::cons(m + 1, lst::cons(m, lst::nil())), // fresh l for the callee m});
///
/// The `acc` pointer aliases a cell owned by the *current* iteration's `_f.l`.
/// `_f` is a loop-body local, so it is destroyed at the end of the iteration,
/// dropping the last reference to that cell. The frame just pushed keeps the
/// now-dangling pointer and dereferences it later via `hd acc`.
///
/// Expected: `go 4 = 15` (checked with `Compute` in Rocq). Actual: 14, plus an
/// ASan heap-use-after-free.
///
/// Without `Set Crane Loopify` the same file extracts to correct code.
struct LoopifyFramePtrEscape {
  struct lst {
    // TYPES
    struct Nil {};

    struct Cons {
      uint64_t a0;
      std::shared_ptr<lst> a1;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    lst() {}

    explicit lst(Nil _v) : v_(_v) {}

    explicit lst(Cons _v) : v_(std::move(_v)) {}

    static lst nil() { return lst(Nil{}); }

    static lst cons(uint64_t a0, crane::shared_child_slot<lst> a1) {
      return lst(Cons{a0, a1.take()});
    }

    // MANIPULATORS
    ~lst() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<lst> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<lst> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    lst(const lst &) = default;
    lst &operator=(const lst &) = default;
    lst(lst &&) = default;
    lst &operator=(lst &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F1>
  static P lst_rect(P f, F1 &&f0, const lst &l) {
    // Explicit stack for the non-tail recursion of lst_rect.
    struct _call {
      const lst *l;
    };

    struct _after_lst_rect {
      uint64_t n;
      std::shared_ptr<lst> l0;
    };

    using _frame = std::variant<_call, _after_lst_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const lst &l = *l_ptr;
        if (std::holds_alternative<lst::Nil>(l.v())) {
          _result = f;
        } else {
          const auto &[n, l0] = std::get<lst::Cons>(l.v());
          _stack.emplace_back(_after_lst_rect{n, l0});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [n, l0] = std::move(std::get<_after_lst_rect>(_popped));
        _stack.pop_back();
        _result = f0(n, *l0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F1>
  static P lst_rec(P f, F1 &&f0, const lst &l) {
    return lst_rect<P>(std::move(f), f0, l);
  }

  static uint64_t hd(const lst &l);
  static uint64_t walk(uint64_t n, const lst &l, const lst &acc);
  static uint64_t go(uint64_t n);
};
