#pragma once
/// @file

#include <type_traits>
#include <variant>

/// `bool_` is the datatype of the boolean values `true` and `false`.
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

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const Bool_ &>
    static P t_rect(F &&t0, const t &t1) {
      const auto &[b] = t1;
      return t0(b);
    }

    template <typename P, typename F> static P t_rec(F &&t0, const t &t1) {
      return t_rect<P>(t0, t1);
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

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const Bool_ &>
  static P M_rect(F &&mkM, const M &m) {
    const auto &[b] = m;
    return mkM(b);
  }

  template <typename P, typename F> static P M_rec(F &&mkM, const M &m) {
    return M_rect<P>(mkM, m);
  }

  static constexpr Bool_ sample = Bool_::TRUE_;
};
