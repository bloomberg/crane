#pragma once
/// @file
/// Under `SharedVariant`, `ob` is a method of `d` making three recursive calls,
/// the first in the match of a pair inside a sum. The frame saved across that
/// call keeps `x` and `y`, which what follows the sum's operand passes on to
/// the calls after it, as pointers; kept as copies, the next frame would point
/// into a handler's local, and `ob` was left recursing on the C++ stack. Found
/// by cranefuzz (FZ_ADT). `t = 35`.

#include "crane_variant.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>

struct LoopifyMethodPairMatchCallIr {
  struct e {
    // DATA
    uint64_t a0;

    // ACCESSORS
    e clone() const { return {a0}; }

    // CREATORS
    static e e0(uint64_t a0) { return {a0}; }

    template <typename P, typename F> P e_rec(F &&e0) const {
      return this->template e_rect<P>(e0);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P e_rect(F &&e0) const {
      const auto &[n] = *this;
      return e0(n);
    }
  };

  struct d {
    // TYPES
    struct D0 {};

    struct D2 {
      std::shared_ptr<std::pair<d, d>> a0;
      crane::shared_box<d> a1;
      crane::shared_box<d> a2;
    };

    using variant_t = crane::shared_variant<D0, D2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    d() {}

    explicit d(D0 _v) : v_(_v) {}

    explicit d(D2 _v) : v_(std::move(_v)) {}

    static d d0() { return d(D0{}); }

    static d d2(std::pair<d, d> a0, d a1, d a2) {
      return d(D2{std::make_shared<std::pair<d, d>>(std::move(a0)),
                  crane::shared_box<d>::make(std::move(a1)),
                  crane::shared_box<d>::make(std::move(a2))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t ob() const {
      const d *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const d *_self;
      };

      struct _after_first_ob {
        const d *x;
        const d *y;
      };

      struct _after_second_ob {
        const d *y;
        uint64_t _tmp4;
      };

      struct _after_third_ob {
        uint64_t _tmp4;
        uint64_t ob_result;
      };

      using _frame = std::variant<_call, _after_first_ob, _after_second_ob,
                                  _after_third_ob>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (crane::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          if (crane::holds_alternative<D0>(_self->v())) {
            _result = 2;
          } else {
            const auto &[p, x, y] = crane::get<D2>(_self->v());
            const auto &[_, b] = *p;
            _stack.emplace_back(_after_first_ob{x.get(), y.get()});
            _stack.emplace_back(_call{&b});
          }
        } else if (crane::holds_alternative<_after_first_ob>(_popped)) {
          const d &y = *crane::get<_after_first_ob>(_popped).y;
          auto [x_ptr, _] = std::move(crane::get<_after_first_ob>(_popped));
          _stack.pop_back();
          const d &x = *x_ptr;
          _stack.emplace_back(_after_second_ob{&y, 1 + _result});
          _stack.emplace_back(_call{x_ptr});
        } else if (crane::holds_alternative<_after_second_ob>(_popped)) {
          auto [y_ptr, _tmp4_saved] =
              std::move(crane::get<_after_second_ob>(_popped));
          _stack.pop_back();
          const d &y = *y_ptr;
          _stack.emplace_back(_after_third_ob{_tmp4_saved, _result});
          _stack.emplace_back(_call{y_ptr});
        } else {
          auto [_tmp4_saved, ob_result] =
              std::move(crane::get<_after_third_ob>(_popped));
          _stack.pop_back();
          _result =
              (_tmp4_saved * UINT64_C(3) + ob_result) * UINT64_C(3) + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F> P d_rec(P d0, F &&d2) const {
      return this->template d_rect<P>(std::move(d0), d2);
    }

    template <typename P, typename F> P d_rect(P d0, F &&d2) const {
      const d *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const d *_self;
      };

      struct _after_first_d_rect {
        std::shared_ptr<std::pair<d, d>> p;
        crane::shared_box<d> d3;
        const d *d4;
      };

      struct _after_second_d_rect {
        std::shared_ptr<std::pair<d, d>> p;
        crane::shared_box<d> d3;
        const d *d4;
        P d_rect_result;
      };

      using _frame =
          std::variant<_call, _after_first_d_rect, _after_second_d_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (crane::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          if (crane::holds_alternative<D0>(_self->v())) {
            _result = d0;
          } else {
            const auto &[p, d3, d4] = crane::get<D2>(_self->v());
            _stack.emplace_back(_after_first_d_rect{p, d3, d4.get()});
            _stack.emplace_back(_call{d3.get()});
          }
        } else if (crane::holds_alternative<_after_first_d_rect>(_popped)) {
          auto [p, d3, d4_ptr] =
              std::move(crane::get<_after_first_d_rect>(_popped));
          _stack.pop_back();
          const d &d4 = *d4_ptr;
          _stack.emplace_back(_after_second_d_rect{std::move(p), std::move(d3),
                                                   &d4, std::move(_result)});
          _stack.emplace_back(_call{d4_ptr});
        } else {
          const d &d4 = *crane::get<_after_second_d_rect>(_popped).d4;
          auto [p, d3, _, d_rect_result] =
              std::move(crane::get<_after_second_d_rect>(_popped));
          _stack.pop_back();
          _result =
              d2(*p, *d3, std::move(d_rect_result), d4, std::move(_result));
        }
      }
      return _result;
    }
  };

  static inline const uint64_t t =
      d::d2(std::make_pair(d::d0(), d::d0()), d::d0(), d::d0()).ob();
};
