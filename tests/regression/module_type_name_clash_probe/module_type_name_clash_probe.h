#pragma once
/// @file

#include <type_traits>
#include <variant>

/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool_ { TRUE_, FALSE_ };

struct ModuleTypeNameClashProbe {
  struct M_Mod {
    struct t {
      // DATA
      Bool_ a0;

      // ACCESSORS
      t clone() const { return {a0}; }

      // CREATORS
      static t t0(Bool_ a0) { return {a0}; }
    };

    template <typename P, typename F0>
      requires std::is_invocable_r_v<P, F0 &, const Bool_ &>
    static P t_rect(F0 &&f, const t &t0) {
      const auto &[b] = t0;
      return f(b);
    }

    template <typename P, typename F0> static P t_rec(F0 &&f, const t &t0) {
      return t_rect<P>(f, t0);
    }
  };

  struct M {
    // DATA
    Bool_ a0;

    // ACCESSORS
    M clone() const { return {a0}; }

    // CREATORS
    static M mkm(Bool_ a0) { return {a0}; }
  };

  template <typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const Bool_ &>
  static P M_rect(F0 &&f, const M &m) {
    const auto &[b] = m;
    return f(b);
  }

  template <typename P, typename F0> static P M_rec(F0 &&f, const M &m) {
    return M_rect<P>(f, m);
  }

  static constexpr Bool_ sample = Bool_::TRUE_;
};
