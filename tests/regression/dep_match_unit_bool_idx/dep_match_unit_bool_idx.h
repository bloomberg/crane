#pragma once
/// @file

#include <cstdint>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct DepMatchUnitBoolIdx {
  struct tagged {
    // TYPES
    struct TA {
      uint64_t a0;
    };

    struct TB {
      bool a0;
    };

    using variant_t = std::variant<TA, TB>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tagged() {}

    explicit tagged(TA _v) : v_(std::move(_v)) {}

    explicit tagged(TB _v) : v_(std::move(_v)) {}

    static tagged ta(uint64_t a0) { return tagged(TA{a0}); }

    static tagged tb(bool a0) { return tagged(TB{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const bool &>
  static P tagged_rect(F &&tA, G &&tB, bool, const tagged &t) {
    if (std::holds_alternative<tagged::TA>(t.v())) {
      const auto &[n] = std::get<tagged::TA>(t.v());
      return tA(n);
    } else {
      const auto &[b0] = std::get<tagged::TB>(t.v());
      return tB(b0);
    }
  }

  template <typename P, typename F, typename G>
  static P tagged_rec(F &&tA, G &&tB, bool _x, const tagged &t) {
    return tagged_rect<P>(tA, tB, _x, t);
  }

  static uint64_t get(const tagged &t);
  static inline const uint64_t go = get(tagged::ta(5));
};
