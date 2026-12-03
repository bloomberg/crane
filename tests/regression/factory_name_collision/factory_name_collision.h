#pragma once
/// @file
/// A constructor's factory method takes its name by lowercasing the
/// constructor, without asking the naming oracle for a fresh one. Two
/// independent sources of collision follow, and both are expected to be
/// resolved by renaming the factory, not by emitting a clash:
///
/// - `lst` is methodified, so the definition `nil` lands inside the same struct
/// as the factory for `Nil`. Both take no argument, so they differ only in
/// return type, which C++ refuses to overload.
///
/// - `Cons` and `CONS` differ only in case, so they lowercase to one factory
/// name and the second declaration redeclares the first.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct FactoryNameCollision {
  enum class Other { ONLY };

  template <typename P> static P other_rect(P only) { return only; }

  template <typename P> static P other_rec(P only) {
    return other_rect<P>(std::move(only));
  }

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

    /// Methodified onto `FactoryNameCollision::lst`: its C++ name must stay
    /// clear of `Nil`'s factory.
    uint64_t nil0() const {
      if (std::holds_alternative<Nil>(this->v())) {
        return 0;
      }
      const auto &[x, _] = std::get<Cons>(this->v());
      return x;
    }

    template <typename P, typename F> P lst_rec(P nil, F &&cons) const {
      return this->template lst_rect<P>(std::move(nil), cons);
    }

    template <typename P, typename F> P lst_rect(P nil, F &&cons) const {
      const lst *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const lst *_self;
      };

      struct _after_lst_rect {
        uint64_t n;
        std::shared_ptr<lst> l0;
      };

      using _frame = std::variant<_call, _after_lst_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Nil>(_self->v())) {
            _result = nil;
          } else {
            const auto &[n, l0] = std::get<Cons>(_self->v());
            _stack.emplace_back(_after_lst_rect{n, l0});
            _stack.emplace_back(_call{l0.get()});
          }
        } else {
          auto [n, l0] = std::move(std::get<_after_lst_rect>(_popped));
          _stack.pop_back();
          _result = cons(n, *l0, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct cased {
    // TYPES
    struct Mk {
      uint64_t a0;
    };

    struct MK0 {
      uint64_t a0;
    };

    using variant_t = std::variant<Mk, MK0>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    cased() {}

    explicit cased(Mk _v) : v_(std::move(_v)) {}

    explicit cased(MK0 _v) : v_(std::move(_v)) {}

    static cased mk(uint64_t a0) { return cased(Mk{a0}); }

    static cased mk0(uint64_t a0) { return cased(MK0{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t uncase() const {
      if (std::holds_alternative<Mk>(this->v())) {
        const auto &[n] = std::get<Mk>(this->v());
        return n;
      } else {
        const auto &[n] = std::get<MK0>(this->v());
        return n + 1;
      }
    }

    template <typename P, typename F, typename G>
    P cased_rec(F &&mk, G &&mK) const {
      return this->template cased_rect<P>(mk, mK);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &>
    P cased_rect(F &&mk, G &&mK) const {
      if (std::holds_alternative<Mk>(this->v())) {
        const auto &[n] = std::get<Mk>(this->v());
        return mk(n);
      } else {
        const auto &[n] = std::get<MK0>(this->v());
        return mK(n);
      }
    }
  };

  static inline const uint64_t head = lst::cons(7, lst::nil()).nil0();
  static inline const uint64_t cased_sum =
      cased::mk(1).uncase() + cased::mk0(1).uncase();
};
