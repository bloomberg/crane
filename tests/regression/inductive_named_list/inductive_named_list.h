#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct InductiveNamedList {
  struct List_ {
    // TYPES
    struct LNil {};

    struct LCons {
      uint64_t a0;
      std::shared_ptr<List_> a1;
    };

    using variant_t = std::variant<LNil, LCons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    List_() {}

    explicit List_(LNil _v) : v_(_v) {}

    explicit List_(LCons _v) : v_(std::move(_v)) {}

    static List_ lnil() { return List_(LNil{}); }

    static List_ lcons(uint64_t a0, crane::shared_child_slot<List_> a1) {
      return List_(LCons{a0, a1.take()});
    }

    // MANIPULATORS
    ~List_() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<List_> {
        if (auto *_alt = std::get_if<LCons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<List_> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    List_(const List_ &) = default;
    List_ &operator=(const List_ &) = default;
    List_(List_ &&) = default;
    List_ &operator=(List_ &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
  static P List_rect(P lNil, F &&lCons, const List_ &l) {
    if (std::holds_alternative<List_::LNil>(l.v())) {
      return lNil;
    }
    const auto &[n, l0] = std::get<List_::LCons>(l.v());
    return lCons(n, *l0, List_rect<P>(std::move(lNil), lCons, *l0));
  }

  template <typename P, typename F>
  static P List_rec(P lNil, F &&lCons, const List_ &l) {
    return List_rect<P>(std::move(lNil), lCons, l);
  }

  static uint64_t len(const List_ &l);
  static inline const uint64_t go = 3;
};
