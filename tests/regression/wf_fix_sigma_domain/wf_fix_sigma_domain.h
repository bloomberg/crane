#pragma once
/// @file
/// Crane bug: an Equations definition by well-founded recursion on a measure of
/// two arguments does not compile. Equations packs the arguments into a `sigma`
/// and recurses with `Fix_F`; Crane lifts that into a helper
/// `template <typename T1> static uint64_t sw_crane_Fix_F(const T1 x)` in which
/// `T1` is the packed argument's type, but the call site instantiates `T1` with
/// the result type: `sw_crane_Fix_F<uint64_t>(sigma<...>{a, b})`. The graph's
/// correctness lemma, extracted alongside, gets the same helper shape and
/// returns `uint64_t` where it builds a `sw_graph`. One argument (`by wf n lt`)
/// is fine.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

/// The `FunctionalInduction f` typeclass is meant to register functional
/// induction principles associated to a function `f`. Such principles are
/// automatically generated for definitions made using `Equations`.
template <typename I, typename A>
concept FunctionalInduction = requires {
  typename I::fun_ind_prf_ty;
} && (requires {
  {
    I::fun_ind_prf()
  }
  -> std::convertible_to<typename I::fun_ind_prf_ty>;
} || requires {
  {
    I::fun_ind_prf
  }
  -> std::convertible_to<typename I::fun_ind_prf_ty>;
});

template <typename A, typename B> struct sigma {
  A pr1;
  B pr2;

  // ACCESSORS
  template <typename CraneU0, typename CraneU1>
  operator sigma<CraneU0, CraneU1>() const {
    return {[&]() -> CraneU0 {
              if constexpr (crane_convertible<CraneU0, const A &>) {
                return crane_convert<CraneU0>(pr1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> CraneU1 {
              if constexpr (crane_convertible<CraneU1, const B &>) {
                return crane_convert<CraneU1>(pr2);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }
};

struct WfFixSigmaDomain {
  template <typename F2>
  static uint64_t sw_functional(uint64_t a, uint64_t b, F2 &&sw0) {
    if (a == 0) {
      return b;
    }
    uint64_t n = a - 1;
    return sw0(b, n) + 1;
  }

  static uint64_t sw(uint64_t a, uint64_t b);
  static uint64_t sw_unfold(uint64_t a, uint64_t b);

  struct sw_graph {
    // TYPES
    struct Sw_graph_equation_1 {
      uint64_t b;
    };

    struct Sw_graph_equation_2 {
      uint64_t a;
      uint64_t b;
      std::shared_ptr<sw_graph> hind;
    };

    using variant_t = std::variant<Sw_graph_equation_1, Sw_graph_equation_2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    sw_graph() {}

    explicit sw_graph(Sw_graph_equation_1 _v) : v_(std::move(_v)) {}

    explicit sw_graph(Sw_graph_equation_2 _v) : v_(std::move(_v)) {}

    static sw_graph sw_graph_equation_1(uint64_t b) {
      return sw_graph(Sw_graph_equation_1{b});
    }

    static sw_graph
    sw_graph_equation_2(uint64_t a, uint64_t b,
                        crane::shared_child_slot<sw_graph> hind) {
      return sw_graph(Sw_graph_equation_2{a, b, hind.take()});
    }

    // MANIPULATORS
    ~sw_graph() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<sw_graph> {
        if (auto *_alt = std::get_if<Sw_graph_equation_2>(&_v)) {
          if (_alt->hind && _alt->hind.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->hind);
          }
        }
        return nullptr;
      };
      std::shared_ptr<sw_graph> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    sw_graph(const sw_graph &) = default;
    sw_graph &operator=(const sw_graph &) = default;
    sw_graph(sw_graph &&) = default;
    sw_graph &operator=(sw_graph &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F0, typename F1>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
  static P sw_graph_rect(F0 &&f, F1 &&f0, uint64_t, uint64_t, uint64_t,
                         const sw_graph &s) {
    if (std::holds_alternative<sw_graph::Sw_graph_equation_1>(s.v())) {
      const auto &[b] = std::get<sw_graph::Sw_graph_equation_1>(s.v());
      return f(b);
    } else {
      const auto &[a, b, hind] = std::get<sw_graph::Sw_graph_equation_2>(s.v());
      return f0(a, b, *hind, sw_graph_rect<P>(f, f0, b, a, sw(b, a), *hind));
    }
  }

  static sw_graph sw_graph_correct(uint64_t a, uint64_t b);

  template <typename P, typename F0, typename F1>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F1 &, const uint64_t &, const uint64_t &,
                                   P>
  static P sw_elim(F0 &&f, F1 &&f0, uint64_t a, uint64_t b) {
    auto f1_impl = [&](auto &_self_f1, uint64_t, uint64_t, uint64_t,
                       const sw_graph &s) -> P {
      if (std::holds_alternative<sw_graph::Sw_graph_equation_1>(s.v())) {
        const auto &[b0] = std::get<sw_graph::Sw_graph_equation_1>(s.v());
        return f(b0);
      } else {
        const auto &[a0, b0, hind] =
            std::get<sw_graph::Sw_graph_equation_2>(s.v());
        return f0(a0, b0, _self_f1(_self_f1, b0, a0, sw(b0, a0), *hind));
      }
    };
    uint64_t _x2 = sw(a, b);
    const sw_graph &s0 = sw_graph_correct(a, b);
    return f1_impl(f1_impl, a, b, _x2, s0);
  }

  template <typename F0, typename F1>
  static crane::obj FunctionalElimination_sw(F0 &&f, F1 &&f0, uint64_t a,
                                             uint64_t b) {
    return sw_elim(f, f0, a, b);
  }

  struct FunctionalInduction_sw {
    using fun_ind_prf_ty = crane::fn<sw_graph(uint64_t, uint64_t)>;

    static crane::fn<sw_graph(uint64_t, uint64_t)> fun_ind_prf() {
      return sw_graph_correct;
    }
  };

  static_assert(FunctionalInduction<FunctionalInduction_sw,
                                    crane::fn<uint64_t(uint64_t, uint64_t)>>);
  static inline const uint64_t result = sw(3, 4);
};
