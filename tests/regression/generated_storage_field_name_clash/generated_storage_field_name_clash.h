#pragma once
/// @file

#include <type_traits>
#include <utility>
#include <variant>

struct GeneratedStorageFieldNameClash {
  /// Generated ADT classes store their backing variant in a private field named
  /// `GeneratedStorageFieldNameClash::d_v_`. If the Rocq inductive itself is
  /// named `GeneratedStorageFieldNameClash::d_v_`, Crane generates a C++ class
  /// `GeneratedStorageFieldNameClash::d_v_` with a data member also named
  /// `GeneratedStorageFieldNameClash::d_v_`. C++ rejects a non-static data
  /// member with the same name as its class, so the generated code does not
  /// compile.
  struct d_v_ {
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
    d_v_() {}

    explicit d_v_(Empty _v) : v_(_v) {}

    explicit d_v_(Flag _v) : v_(std::move(_v)) {}

    static d_v_ empty() { return d_v_(Empty{}); }

    static d_v_ flag(bool a0) { return d_v_(Flag{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const bool &>
  static P d_v_prect(P empty, F &&flag, const d_v_ &d) {
    if (std::holds_alternative<d_v_::Empty>(d.v())) {
      return empty;
    }
    const auto &[b] = std::get<d_v_::Flag>(d.v());
    return flag(b);
  }

  template <typename P, typename F>
  static P d_v_prec(P empty, F &&flag, const d_v_ &d) {
    return d_v_prect<P>(std::move(empty), flag, d);
  }

  static bool is_flag(const d_v_ &x);
  static inline const bool sample = is_flag(d_v_::flag(true));
};
