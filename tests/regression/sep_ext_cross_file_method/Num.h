#pragma once
/// @file

#include "crane_fn.h"
#include <memory>
#include <utility>
#include <variant>

namespace Num {
struct Num {
  // TYPES
  struct Zero {};

  struct Succ {
    std::shared_ptr<Num> n;
  };

  using variant_t = std::variant<Zero, Succ>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Num() {}

  explicit Num(Zero _v) : v_(_v) {}

  explicit Num(Succ _v) : v_(std::move(_v)) {}

  static Num zero() { return Num(Zero{}); }

  static Num succ(crane::shared_child_slot<Num> n) {
    return Num(Succ{n.take()});
  }

  // MANIPULATORS
  ~Num();
  Num(const Num &) = default;
  Num &operator=(const Num &) = default;
  Num(Num &&) = default;
  Num &operator=(Num &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};
} // namespace Num
