#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

/// KNOWN BUG: use-after-free from loopifying mutual recursion.
///
/// `even_step` and `odd_step` are mutually tail recursive. Loopification turns
/// each into a single loop by inlining one step of its partner. The partner's
/// list argument is a freshly built value, so it is materialised as a
/// block-scoped temporary bound to a const reference:
///
/// const lst \&_inl_l = lst::cons(a0 + 1, lst::nil()); ... const auto
/// \&`a0, a1` = std::get\<Cons\>(_inl_l.v()); _loop_s = _inl_s + a0; _loop_keep
/// = crane_raw(a1); // points INTO the temporary _loop_l = lst::cons(a0,
/// lst::cons(a0, lst::nil())); _loop_n = m;
///
/// `_loop_keep` is published out of the loop body while pointing at a cell
/// owned solely by `_inl_l`. Lifetime extension only keeps that temporary alive
/// to the end of the enclosing block, so it dies at the end of the iteration
/// and `_loop_keep` dangles before the next iteration reads it through `hd`.
///
/// Expected: `go 8 = 16`, `go 7 = 12` (checked with `Compute` in Rocq). Actual:
/// `go 8` returns 12, plus an ASan heap-use-after-free.
///
/// Without `Set Crane Loopify` the same file extracts to correct code.
struct LoopifyMutualInlineTemp {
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

  static lst build(uint64_t n, lst acc);
  static uint64_t hd(const lst &l);
  static uint64_t even_step(uint64_t n, const lst &l, const lst &keep,
                            uint64_t s);
  static uint64_t odd_step(uint64_t n, const lst &l, const lst &keep,
                           uint64_t s);
  static uint64_t go(uint64_t n);
};
