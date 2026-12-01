#pragma once
/// @file
/// Crane bug: a value of a type computed from an index, built at a
/// container that a type mapping provides, boxes its
/// payload but keeps the mapping's concrete type argument.  Deep erasure
/// stores `den (TOpt a)` as an `option` of boxes, and Crane's own `List`
/// is built that way (`regression/den_value_not_deep_erased`); a mapped
/// constructor template's `%t0` is still filled with the concrete type:
/// <tt>std::make_optional\<std::optional\<uint64_t\>\>(crane::obj(\.\.\.))</tt>
/// for the
/// literal `Some (Some 5)` and for the call `mk n`: "no matching function
/// for call to 'make_optional'".

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct ValueFamilyOverMappedContainer {
  struct ty {
    // TYPES
    struct TNat {};

    struct TOpt {
      std::shared_ptr<ty> a0;
    };

    using variant_t = std::variant<TNat, TOpt>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ty() {}

    explicit ty(TNat _v) : v_(_v) {}

    explicit ty(TOpt _v) : v_(std::move(_v)) {}

    static ty tnat() { return ty(TNat{}); }

    static ty topt(crane::shared_child_slot<ty> a0) {
      return ty(TOpt{a0.take()});
    }

    // MANIPULATORS
    ~ty() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<ty> {
        if (auto *_alt = std::get_if<TOpt>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a0);
          }
        }
        return nullptr;
      };
      std::shared_ptr<ty> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    ty(const ty &) = default;
    ty &operator=(const ty &) = default;
    ty(ty &&) = default;
    ty &operator=(ty &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename F1>
  static T1 ty_rect(T1 f, F1 &&f0, const ty &t) {
    if (std::holds_alternative<typename ty::TNat>(t.v())) {
      return f;
    } else {
      const auto &[a0] = std::get<typename ty::TOpt>(t.v());
      return f0(*a0, ty_rect<T1>(std::move(f), f0, *a0));
    }
  }

  template <typename T1, typename F1>
  static T1 ty_rec(T1 f, F1 &&f0, const ty &t) {
    return ty_rect<T1>(std::move(f), f0, t);
  }

  using den = crane::obj;
  static uint64_t sz(const ty &t, den n);
  static inline const std::optional<std::optional<uint64_t>> v =
      std::make_optional<std::optional<uint64_t>>(
          std::make_optional<uint64_t>(UINT64_C(5)));
  static inline const uint64_t from_literal =
      sz(ty::topt(ty::topt(ty::tnat())), v);
  static std::optional<uint64_t> mk(uint64_t n);
  static inline const uint64_t from_call =
      sz(ty::topt(ty::tnat()), mk(UINT64_C(4)));
};
