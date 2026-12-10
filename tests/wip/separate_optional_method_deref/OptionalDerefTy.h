#pragma once
/// @file

#include <cstdint>
#include <utility>
#include <variant>

namespace OptionalDerefTy {
struct D {
  // TYPES
  struct D0 {
    uint64_t a0;
  };

  struct E {
    bool a0;
  };

  using variant_t = std::variant<D0, E>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  D() {}

  explicit D(D0 _v) : v_(std::move(_v)) {}

  explicit D(E _v) : v_(std::move(_v)) {}

  static D d0(uint64_t a0) { return D(D0{a0}); }

  static D e(bool a0) { return D(E{a0}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  uint64_t low() const {
    if (std::holds_alternative<E>(this->v())) {
      return 0;
    }
    const auto &[n] = std::get<D0>(this->v());
    return n;
  }
};
} // namespace OptionalDerefTy
