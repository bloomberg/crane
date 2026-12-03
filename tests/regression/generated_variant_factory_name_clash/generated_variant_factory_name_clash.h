#pragma once
/// @file

#include <type_traits>
#include <utility>
#include <variant>

struct GeneratedVariantFactoryNameClash {
  /// Constructors become static factory methods on the generated C++ class. A
  /// constructor named `Variant_t` lowers to a factory named `variant_t`, which
  /// collides with Crane's internal `using variant_t = ...` alias for the
  /// backing `std::variant`. The generated C++ does not compile because a
  /// member type alias and a static member function cannot share this name
  /// cleanly.
  struct token {
    // TYPES
    struct Variant_t {};

    struct Other {
      bool a0;
    };

    using variant_t = std::variant<Variant_t, Other>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    token() {}

    explicit token(Variant_t _v) : v_(_v) {}

    explicit token(Other _v) : v_(std::move(_v)) {}

    static token Variant_t_() { return token(Variant_t{}); }

    static token other(bool a0) { return token(Other{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const bool &>
  static P token_rect(P variant_t, F &&other, const token &t) {
    if (std::holds_alternative<token::Variant_t>(t.v())) {
      return variant_t;
    }
    const auto &[b] = std::get<token::Other>(t.v());
    return other(b);
  }

  template <typename P, typename F>
  static P token_rec(P variant_t, F &&other, const token &t) {
    return token_rect<P>(std::move(variant_t), other, t);
  }

  static bool is_variant(const token &t);
  static inline const bool sample = is_variant(token::Variant_t_());
};
