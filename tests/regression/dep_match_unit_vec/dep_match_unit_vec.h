#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

struct DepMatchUnitVec {
  template <typename A> struct vec {
    // TYPES
    struct Vnil {};

    struct Vcons {
      uint64_t n;
      A a1;
      std::shared_ptr<vec<A>> a2;
    };

    using variant_t = std::variant<Vnil, Vcons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    vec() {}

    explicit vec(Vnil _v) : v_(_v) {}

    explicit vec(Vcons _v) : v_(std::move(_v)) {}

    static vec<A> vnil() { return vec<A>(Vnil{}); }

    static vec<A> vcons(uint64_t n, A a1, crane::shared_child_slot<vec<A>> a2) {
      return vec<A>(Vcons{n, std::move(a1), a2.take()});
    }

    // MANIPULATORS
    ~vec() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<vec<A>> {
        if (auto *_alt = std::get_if<Vcons>(&_v)) {
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a2);
          }
        }
        return nullptr;
      };
      std::shared_ptr<vec<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    vec(const vec &) = default;
    vec &operator=(const vec &) = default;
    vec(vec &&) = default;
    vec &operator=(vec &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F1>
  static P vec_rect(P f, F1 &&f0, uint64_t, const vec<A> &v) {
    if (std::holds_alternative<typename vec<A>::Vnil>(v.v())) {
      return f;
    } else {
      const auto &[n, y, v0] = std::get<typename vec<A>::Vcons>(v.v());
      return f0(n, y, *v0, vec_rect<A, P>(std::move(f), f0, n, *v0));
    }
  }

  template <typename A, typename P, typename F1>
  static P vec_rec(P f, F1 &&f0, uint64_t _x, const vec<A> &v) {
    return vec_rect<A, P>(std::move(f), f0, _x, v);
  }

  static uint64_t head(uint64_t _x, const vec<uint64_t> &v);
  static inline const uint64_t go = head(
      0, vec<uint64_t>::vcons(UINT64_C(0), UINT64_C(5), vec<uint64_t>::vnil()));
};
