#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct CountLoopTestTarget {
  struct instruction {
    // TYPES
    struct ISZ {
      uint64_t a0;
      uint64_t a1;
    };

    struct NOP {};

    using variant_t = std::variant<ISZ, NOP>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instruction() {}

    explicit instruction(ISZ _v) : v_(std::move(_v)) {}

    explicit instruction(NOP _v) : v_(_v) {}

    static instruction isz(uint64_t a0, uint64_t a1) {
      return instruction(ISZ{a0, a1});
    }

    static instruction nop() { return instruction(NOP{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &, const uint64_t &>
  static P instruction_rect(F0 &&f, P f0, const instruction &i) {
    if (std::holds_alternative<instruction::ISZ>(i.v())) {
      const auto &[n, n0] = std::get<instruction::ISZ>(i.v());
      return f(n, n0);
    } else {
      return f0;
    }
  }

  template <typename P, typename F0>
  static P instruction_rec(F0 &&f, P f0, const instruction &i) {
    return instruction_rect<P>(f, std::move(f0), i);
  }

  static instruction count_loop_test(uint64_t loop_addr);
  static uint64_t target_of(const instruction &i);
  static inline const uint64_t t = target_of(count_loop_test(37));
};
