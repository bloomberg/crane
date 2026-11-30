#pragma once
/// @file
/// Loops built tail modulo cons whose turns the Perceus reuse cursor
/// cannot all follow, or follows only by reading first what the turn reads
/// of the cell it rebuilds.
///
/// The cursor holds the cell it stands on by an owning handle, steals the
/// field it walks on to, and rebuilds the cell as the turn's outermost one.
/// `keep_even` walks on by a turn building nothing, which once left the
/// handle on the cell it had left: the next steal took a field out of a
/// cell the loop did not own, emptying the caller's shared list.  Such a
/// turn now steps the handle too, releasing the cell it leaves, and
/// `skip_sums`'s reads the field it steals, whole, before the steal. `swap`
/// walks two
/// cells at a time: the field it stole was the second cell's, whose
/// uniqueness nothing tested.  `stutter`, `scale` and `suffix_sums` read the
/// cell after the steal or the rebuilding: the inner cell's argument, the
/// next accumulator, and the walked list whole, each through the rebuilt
/// cell or the emptied field.

#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>
#define CRANE_NON_ATOMIC_RC 1
#include "crane_fn.h"
#include "rc.h"
#include "small_vector.h"

struct Nat {
  static bool even(uint64_t n);
};

struct LoopifyReuseCursorTurns {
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

  template <typename T1, typename F1>
  static T1 lst_rect(T1 f, F1 &&f0, const lst &l) {
    // Explicit stack replaces the non-tail recursion of lst_rect: _call frames
    // are pending calls, _after frames resume a caller.
    struct _call {
      const lst *l;
    };

    struct _after_lst_rect_in_Cons {
      uint64_t a0;
      crane::rc<lst> a1;
    };

    using _frame = std::variant<_call, _after_lst_rect_in_Cons>;
    T1 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const lst &l = *_f.l;
        if (std::holds_alternative<typename lst::Nil>(l.v())) {
          _result = f;
        } else {
          const auto &[a0, a1] = std::get<typename lst::Cons>(l.v());
          _stack.emplace_back(_after_lst_rect_in_Cons{a0, a1});
          _stack.emplace_back(_call{crane_raw(a1)});
        }
      } else {
        auto _f = std::move(std::get<_after_lst_rect_in_Cons>(_popped));
        _stack.pop_back();
        uint64_t a0 = _f.a0;
        crane::rc<lst> a1 = std::move(_f.a1);
        _result = f0(a0, *a1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename T1, typename F1>
  static T1 lst_rec(T1 f, F1 &&f0, const lst &l) {
    return lst_rect<T1>(std::move(f), f0, l);
  }

  static uint64_t sum(const lst &l);
  static lst keep_even(lst l);
  static lst skip_sums(uint64_t seen, lst l);
  static lst swap(lst l);
  static lst stutter(lst l);
  static lst scale(uint64_t acc, lst l);
  static lst suffix_sums(lst l);
};
