#pragma once
/// @file
/// Contributed by Laurent Théry (INRIA); Adapted to Coq V8 by the Coq
/// Development Team.

#include "crane_fn.h"
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <utility>
#include <variant>

#include "Ascii.h"

namespace String {
/// Implementation of string as list of ascii characters.
struct String {
  // TYPES
  struct EmptyString {};

  struct String0 {
    Ascii::Ascii a0;
    std::shared_ptr<String> a1;
  };

  using variant_t = std::variant<EmptyString, String0>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  String() {}

  explicit String(EmptyString _v) : v_(_v) {}

  explicit String(String0 _v) : v_(std::move(_v)) {}

  static String emptystring() { return String(EmptyString{}); }

  static String string0(Ascii::Ascii a0, crane::shared_child_slot<String> a1) {
    return String(String0{std::move(a0), a1.take()});
  }

  static String of(std::initializer_list<Ascii::Ascii> xs);
  // MANIPULATORS
  ~String();
  String(const String &) = default;
  String &operator=(const String &) = default;
  String(String &&) = default;
  String &operator=(String &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  /// Length.
  uint64_t length() const;
};
} // namespace String
