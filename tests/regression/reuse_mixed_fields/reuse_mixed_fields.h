#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct ReuseMixedFields {
  /// Two constructors with same arity but different field types.
  struct payload {
    // TYPES
    struct AsNat {
      uint64_t a0;
      uint64_t a1;
    };

    struct AsPair {
      uint64_t a0;
      uint64_t a1;
    };

    using variant_t = std::variant<AsNat, AsPair>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    payload() {}

    explicit payload(AsNat _v) : v_(std::move(_v)) {}

    explicit payload(AsPair _v) : v_(std::move(_v)) {}

    static payload asnat(uint64_t a0, uint64_t a1) {
      return payload(AsNat{a0, a1});
    }

    static payload aspair(uint64_t a0, uint64_t a1) {
      return payload(AsPair{a0, a1});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &,
                                   const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &, const uint64_t &>
  static P payload_rect(F &&asNat, G &&asPair, const payload &p) {
    if (std::holds_alternative<payload::AsNat>(p.v())) {
      const auto &[n, n0] = std::get<payload::AsNat>(p.v());
      return asNat(n, n0);
    } else {
      const auto &[n, n0] = std::get<payload::AsPair>(p.v());
      return asPair(n, n0);
    }
  }

  template <typename P, typename F, typename G>
  static P payload_rec(F &&asNat, G &&asPair, const payload &p) {
    return payload_rect<P>(asNat, asPair, p);
  }

  /// Forces d to be owned through the else branch. The match branch has reuse
  /// candidates: both AsNat and AsPair have arity 2.
  static payload swap_tag_or_id(const payload &p, bool do_swap);
  /// test1: swap AsNat 10 20 -\> should be AsPair 20 10. With reuse bug:
  /// variant stays AsNat, fields are 20, 10. Match sees AsNat -\> returns first
  /// field + 1000 = 1020. Correct: Match sees AsPair -\> returns first field =
  /// 20.
  static inline const uint64_t test1 = []() {
    auto &&_sv = swap_tag_or_id(payload::asnat(10, 20), true);
    if (std::holds_alternative<payload::AsNat>(_sv.v())) {
      const auto &[a, _] = std::get<payload::AsNat>(_sv.v());
      return a + 1000;
    } else {
      const auto &[a, _] = std::get<payload::AsPair>(_sv.v());
      return a;
    }
  }();
  /// test2: chain two swaps. Should be identity. swap(swap(AsNat 5 6)) =
  /// swap(AsPair 6 5) = AsNat 5 6. With reuse bug: first swap returns AsNat 6 5
  /// (wrong tag), second swap matches AsNat -\> returns AsNat 5 6 (right tag
  /// but swapped fields).
  static inline const uint64_t test2 = []() {
    auto &&_sv =
        swap_tag_or_id(swap_tag_or_id(payload::asnat(5, 6), true), true);
    if (std::holds_alternative<payload::AsNat>(_sv.v())) {
      const auto &[a, b] = std::get<payload::AsNat>(_sv.v());
      return a * 10 + b;
    } else {
      const auto &[a, b] = std::get<payload::AsPair>(_sv.v());
      return a * 10 + b + 1000;
    }
  }();
};
