#pragma once
/// @file

#include <type_traits>
#include <utility>
#include <variant>

struct GeneratedVariantAliasNameClash {
  /// Generated ADT classes contain an internal alias named
  /// `GeneratedVariantAliasNameClash::variant_t` for the backing
  /// `std::variant`. If the Rocq inductive itself is named
  /// `GeneratedVariantAliasNameClash::variant_t`, Crane generates a C++ class
  /// `GeneratedVariantAliasNameClash::variant_t` that also declares
  /// `using variant_t = ...` inside the class. C++ rejects this because the
  /// nested type alias has the same name as the enclosing class.
  struct variant_t0 {
    // TYPES
    struct Empty {};

    struct Flag {
      bool a0;
    };

    using variant_t = std::variant<Empty, Flag>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    variant_t0() {}

    explicit variant_t0(Empty _v) : v_(_v) {}

    explicit variant_t0(Flag _v) : v_(std::move(_v)) {}

    static variant_t0 empty() { return variant_t0(Empty{}); }

    static variant_t0 flag(bool a0) { return variant_t0(Flag{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const bool &>
  static P variant_t_rect(P empty, F &&flag, const variant_t0 &v) {
    if (std::holds_alternative<variant_t0::Empty>(v.v())) {
      return empty;
    }
    const auto &[b] = std::get<variant_t0::Flag>(v.v());
    return flag(b);
  }

  template <typename P, typename F>
  static P variant_t_rec(P empty, F &&flag, const variant_t0 &v) {
    return variant_t_rect<P>(std::move(empty), flag, v);
  }

  static bool is_flag(const variant_t0 &x);
  static inline const bool sample = is_flag(variant_t0::flag(true));
};
