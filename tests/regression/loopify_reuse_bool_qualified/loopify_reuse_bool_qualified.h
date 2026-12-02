#pragma once
/// @file

#include <cstdint>
#include <memory>
#include <utility>
#include <variant>
#define CRANE_NON_ATOMIC_RC 1
#include "rc.h"
#include "small_vector.h"

/// Codegen bug: the generated C++ does not compile.
///
/// With Loopify + Reuse + NonAtomicRc all on, the TMC loop emits a
/// reuse-uniqueness latch
///
/// LoopifyReuseBoolQualified::bool _uniq = true;   \<-- qualified `bool`
///
/// inside the extracted module's namespace, so clang rejects it with "expected
/// unqualified-id" and every later use of `_uniq` is an undeclared identifier.
///
/// Root cause: `src/loopify.ml:3406` declares the latch with
/// `Tid (Id.of_string "bool", [])`. `Tid` is the *user-defined* type
/// constructor, so the printer prefixes it with the current module namespace; a
/// builtin needs a raw type instead.
///
/// Any TMC-shaped fixpoint triggers it. All three options are required:
/// dropping `Set Crane Reuse.` removes the latch and the file compiles.
struct LoopifyReuseBoolQualified {
  struct lst {
    // TYPES
    struct Nil {};

    struct Cons {
      uint64_t a0;
      crane::rc<lst> a1;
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

    static lst cons(uint64_t a0, crane::child_slot<lst> a1) {
      return lst(Cons{a0, a1.take()});
    }

    static lst cons_crane_reuse(crane::rc<lst> _tok, uint64_t a0, lst a1) {
      return lst(
          Cons{a0,
               crane::make_rc_reusing<lst>(std::move(_tok), std::move(a1))});
    }

    // MANIPULATORS
    ~lst() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> crane::rc<lst> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      crane::rc<lst> _cur = _next(v_mut());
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
      crane::rc<lst> l0;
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
  static uint64_t sum(const lst &l);
  static lst incr(lst l);
  static uint64_t go(uint64_t n);
};
