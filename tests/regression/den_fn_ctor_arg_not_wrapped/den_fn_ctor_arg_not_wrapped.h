#pragma once
/// @file
/// Crane bug: a function passed to a constructor for a field of type `den t` is
/// stored in the field's `std::any` unwrapped. The consumer reads every
/// function-typed `den` value as a `crane::fn<crane::obj(crane::obj)>`, so
/// producers erase functions through `crane_erase_fn`; a function passed to an
/// ordinary function's `den` parameter gets that wrapper, but the factory
/// argument `box::box0(S)` does not, and `unbox fb 4` throws
/// `std::bad_any_cast`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <functional>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct DenFnCtorArgNotWrapped {
  struct ty {
    // TYPES
    struct TNat {};

    struct TFun {
      std::shared_ptr<ty> a0;
      std::shared_ptr<ty> a1;
    };

    using variant_t = std::variant<TNat, TFun>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ty() {}

    explicit ty(TNat _v) : v_(_v) {}

    explicit ty(TFun _v) : v_(std::move(_v)) {}

    static ty tnat() { return ty(TNat{}); }

    static ty tfun(crane::shared_child_slot<ty> a0,
                   crane::shared_child_slot<ty> a1) {
      return ty(TFun{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~ty() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<TNat>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<TFun>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<ty>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<TFun>(&_v)) {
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

    ty(const ty &) = default;
    ty &operator=(const ty &) = default;
    ty(ty &&) = default;
    ty &operator=(ty &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F> P ty_rec(P tNat, F &&tFun) const {
      return this->template ty_rect<P>(std::move(tNat), tFun);
    }

    template <typename P, typename F> P ty_rect(P tNat, F &&tFun) const {
      const ty *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const ty *_self;
      };

      struct _after_first_ty_rect {
        std::shared_ptr<ty> t0;
        const ty *t1;
      };

      struct _after_second_ty_rect {
        std::shared_ptr<ty> t0;
        const ty *t1;
        P ty_rect_result;
      };

      using _frame =
          std::variant<_call, _after_first_ty_rect, _after_second_ty_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<TNat>(_self->v())) {
            _result = tNat;
          } else {
            const auto &[t0, t1] = std::get<TFun>(_self->v());
            _stack.emplace_back(_after_first_ty_rect{t0, t1.get()});
            _stack.emplace_back(_call{t0.get()});
          }
        } else if (std::holds_alternative<_after_first_ty_rect>(_popped)) {
          auto [t0, t1_ptr] =
              std::move(std::get<_after_first_ty_rect>(_popped));
          _stack.pop_back();
          const ty &t1 = *t1_ptr;
          _stack.emplace_back(
              _after_second_ty_rect{std::move(t0), &t1, std::move(_result)});
          _stack.emplace_back(_call{t1_ptr});
        } else {
          const ty &t1 = *std::get<_after_second_ty_rect>(_popped).t1;
          auto [t0, _, ty_rect_result] =
              std::move(std::get<_after_second_ty_rect>(_popped));
          _stack.pop_back();
          _result =
              tFun(*t0, std::move(ty_rect_result), t1, std::move(_result));
        }
      }
      return _result;
    }
  };

  using den = crane::obj;

  struct box {
    // DATA
    den a0;

    // ACCESSORS
    box clone() const { return {a0}; }

    // CREATORS
    static box box0(den a0) { return {std::move(a0)}; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const den &>
  static P box_rect(const ty &, F &&box0, const box &b) {
    const auto &[d] = b;
    return box0(d);
  }

  template <typename P, typename F>
  static P box_rec(const ty &_x, F &&box0, const box &b) {
    return box_rect<P>(_x, box0, b);
  }

  static den unbox(const ty &_x, const box &b);
  static inline const box fb =
      box::box0(crane_erase_fn([](uint64_t x) { return x + 1; }));
  static inline const uint64_t result =
      crane::any_cast<uint64_t>(
          crane::any_cast<crane::fn<crane::obj(crane::obj)>>(
              unbox(ty::tfun(ty::tnat(), ty::tnat()), fb))(
              crane::obj(UINT64_C(4))));
};
