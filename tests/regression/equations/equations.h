#pragma once
/// @file

#include "fn.h"
#include "obj.h"
#include "saturating.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <numeric>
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

/// Implementation of `NAxiomsSig` by `nat`.
struct Nat {
  static bool even(uint64_t n);
  /// We provide here some bitwise operations for unary numbers. Some might be
  /// really naive, they are just there for fulfilling the same interface as
  /// other for natural representations. As soon as binary representations such
  /// as NArith are available, it is clearly better to convert to/from them and
  /// use their ops.
  static uint64_t div2(uint64_t n);
};

struct Equations {
  template <typename F>
  static uint64_t gcd_clause_3(uint64_t n, uint64_t n0, bool refine, F &&gcd0) {
    if (refine) {
      return gcd0(
          std::make_pair(n + 1,
                         crane::saturating_sub<uint64_t>(n0 + 1, n + 1)));
    }
    return gcd0(
        std::make_pair(crane::saturating_sub<uint64_t>(n + 1, n0 + 1), n0 + 1));
  }

  template <typename F>
  static uint64_t gcd_functional(std::pair<uint64_t, uint64_t> p, F &&gcd0) {
    const auto &[n, n0] = p;
    if (n == 0) {
      return n0;
    }
    uint64_t n1 = n - 1;
    if (n0 == 0) {
      return n1 + 1;
    }
    uint64_t n2 = n0 - 1;
    return gcd_clause_3(n1, n2, n1 + 1 < n2 + 1, gcd0);
  }

  static uint64_t gcd(std::pair<uint64_t, uint64_t> x);
  static uint64_t gcd_unfold_clause_3(uint64_t n, uint64_t n0, bool refine);
  static uint64_t gcd_unfold(std::pair<uint64_t, uint64_t> p);
  struct gcd_graph;
  struct gcd_clause_3_graph;

  struct gcd_graph {
    // TYPES
    struct Gcd_graph_equation_1 {
      uint64_t y;
    };

    struct Gcd_graph_equation_2 {
      uint64_t n;
    };

    struct Gcd_graph_refinement_3 {
      uint64_t n;
      uint64_t n0;
      std::shared_ptr<gcd_clause_3_graph> hind;
    };

    using variant_t = std::variant<Gcd_graph_equation_1, Gcd_graph_equation_2,
                                   Gcd_graph_refinement_3>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    gcd_graph() {}

    explicit gcd_graph(Gcd_graph_equation_1 _v) : v_(std::move(_v)) {}

    explicit gcd_graph(Gcd_graph_equation_2 _v) : v_(std::move(_v)) {}

    explicit gcd_graph(Gcd_graph_refinement_3 _v) : v_(std::move(_v)) {}

    static gcd_graph gcd_graph_equation_1(uint64_t y) {
      return gcd_graph(Gcd_graph_equation_1{y});
    }

    static gcd_graph gcd_graph_equation_2(uint64_t n) {
      return gcd_graph(Gcd_graph_equation_2{n});
    }

    static gcd_graph gcd_graph_refinement_3(uint64_t n, uint64_t n0,
                                            gcd_clause_3_graph hind) {
      return gcd_graph(Gcd_graph_refinement_3{
          n, n0, std::make_shared<gcd_clause_3_graph>(std::move(hind))});
    }

    // MANIPULATORS
    ~gcd_graph() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Gcd_graph_refinement_3>(&_v)) {
          if (_alt->hind && _alt->hind.use_count() == 1) {
            _stack.push_back(std::move(_alt->hind));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<gcd_graph>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp =
                  crane::any_cast<std::shared_ptr<gcd_clause_3_graph>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<
                      gcd_clause_3_graph::Gcd_clause_3_graph_equation_1>(&_pv)) {
                if (_alt->hind && _alt->hind.use_count() == 1) {
                  _stack.push_back(std::move(_alt->hind));
                }
              }
              if (auto *_alt = std::get_if<
                      gcd_clause_3_graph::Gcd_clause_3_graph_equation_2>(&_pv)) {
                if (_alt->hind && _alt->hind.use_count() == 1) {
                  _stack.push_back(std::move(_alt->hind));
                }
              }
            }
          }
        }
      }
    }

    gcd_graph(const gcd_graph &) = default;
    gcd_graph &operator=(const gcd_graph &) = default;
    gcd_graph(gcd_graph &&) = default;
    gcd_graph &operator=(gcd_graph &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct gcd_clause_3_graph {
    // TYPES
    struct Gcd_clause_3_graph_equation_1 {
      uint64_t n;
      uint64_t n0;
      std::shared_ptr<gcd_graph> hind;
    };

    struct Gcd_clause_3_graph_equation_2 {
      uint64_t n;
      uint64_t n0;
      std::shared_ptr<gcd_graph> hind;
    };

    using variant_t = std::variant<Gcd_clause_3_graph_equation_1,
                                   Gcd_clause_3_graph_equation_2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    gcd_clause_3_graph() {}

    explicit gcd_clause_3_graph(Gcd_clause_3_graph_equation_1 _v)
        : v_(std::move(_v)) {}

    explicit gcd_clause_3_graph(Gcd_clause_3_graph_equation_2 _v)
        : v_(std::move(_v)) {}

    static gcd_clause_3_graph
    gcd_clause_3_graph_equation_1(uint64_t n, uint64_t n0, gcd_graph hind) {
      return gcd_clause_3_graph(Gcd_clause_3_graph_equation_1{
          n, n0, std::make_shared<gcd_graph>(std::move(hind))});
    }

    static gcd_clause_3_graph
    gcd_clause_3_graph_equation_2(uint64_t n, uint64_t n0, gcd_graph hind) {
      return gcd_clause_3_graph(Gcd_clause_3_graph_equation_2{
          n, n0, std::make_shared<gcd_graph>(std::move(hind))});
    }

    // MANIPULATORS
    ~gcd_clause_3_graph() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Gcd_clause_3_graph_equation_1>(&_v)) {
          if (_alt->hind && _alt->hind.use_count() == 1) {
            _stack.push_back(std::move(_alt->hind));
          }
        }
        if (auto *_alt = std::get_if<Gcd_clause_3_graph_equation_2>(&_v)) {
          if (_alt->hind && _alt->hind.use_count() == 1) {
            _stack.push_back(std::move(_alt->hind));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp =
                crane::any_cast<std::shared_ptr<gcd_clause_3_graph>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<gcd_graph>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt =
                      std::get_if<gcd_graph::Gcd_graph_refinement_3>(&_pv)) {
                if (_alt->hind && _alt->hind.use_count() == 1) {
                  _stack.push_back(std::move(_alt->hind));
                }
              }
            }
          }
        }
      }
    }

    gcd_clause_3_graph(const gcd_clause_3_graph &) = default;
    gcd_clause_3_graph &operator=(const gcd_clause_3_graph &) = default;
    gcd_clause_3_graph(gcd_clause_3_graph &&) = default;
    gcd_clause_3_graph &operator=(gcd_clause_3_graph &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename P0, typename F, typename G, typename H>
    requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &>
  static P
  gcd_graph_mut(F &&gcd_graph_equation_3, G &&gcd_graph_equation_4,
                H &&gcd_graph_refinement_4,
                const std::type_identity_t<
                    crane::fn<P0(uint64_t, uint64_t, gcd_graph,
                                 P)>> &gcd_clause_3_graph_equation_3,
                const std::type_identity_t<
                    crane::fn<P0(uint64_t, uint64_t, gcd_graph,
                                 P)>> &gcd_clause_3_graph_equation_4,
                std::pair<uint64_t, uint64_t> x, uint64_t x0,
                const gcd_graph &x1) {
    auto f_impl =
        [&](auto &_self_f, auto &_self_f0, std::pair<uint64_t, uint64_t>,
            uint64_t, const gcd_graph &g) -> P {
          if (std::holds_alternative<gcd_graph::Gcd_graph_equation_1>(g.v())) {
            const auto &[y] = std::get<gcd_graph::Gcd_graph_equation_1>(g.v());
            return gcd_graph_equation_3(y);
          } else if (std::holds_alternative<gcd_graph::Gcd_graph_equation_2>(
                         g.v())) {
            const auto &[n0] = std::get<gcd_graph::Gcd_graph_equation_2>(g.v());
            return gcd_graph_equation_4(n0);
          } else {
            const auto &[n0, n1, hind] =
                std::get<gcd_graph::Gcd_graph_refinement_3>(g.v());
            return gcd_graph_refinement_4(
                n0, n1, *hind,
                _self_f0(_self_f, _self_f0, n0, n1, n0 + 1 < n1 + 1,
                         gcd_unfold_clause_3(n0, n1, n0 + 1 < n1 + 1), *hind));
          }
        };
    auto f0_impl = [&](auto &_self_f, auto &_self_f0, uint64_t, uint64_t, bool,
                       uint64_t, const gcd_clause_3_graph &g) -> P0 {
      if (std::holds_alternative<
              gcd_clause_3_graph::Gcd_clause_3_graph_equation_1>(g.v())) {
        const auto &[n2, n3, hind] =
            std::get<gcd_clause_3_graph::Gcd_clause_3_graph_equation_1>(g.v());
        return gcd_clause_3_graph_equation_3(
            n2, n3, *hind,
            _self_f(
                _self_f, _self_f0,
                std::make_pair(n2 + 1,
                               crane::saturating_sub<uint64_t>(n3 + 1, n2 + 1)),
                gcd(std::make_pair(
                    n2 + 1, crane::saturating_sub<uint64_t>(n3 + 1, n2 + 1))),
                *hind));
      } else {
        const auto &[n2, n3, hind] =
            std::get<gcd_clause_3_graph::Gcd_clause_3_graph_equation_2>(g.v());
        return gcd_clause_3_graph_equation_4(
            n2, n3, *hind,
            _self_f(
                _self_f, _self_f0,
                std::make_pair(crane::saturating_sub<uint64_t>(n2 + 1, n3 + 1),
                               n3 + 1),
                gcd(std::make_pair(
                    crane::saturating_sub<uint64_t>(n2 + 1, n3 + 1), n3 + 1)),
                *hind));
      }
    };
    auto f = [&](const gcd_graph &g) -> P {
      return f_impl(f_impl, f0_impl, x, x0, g);
    };
    auto f0 = [&](uint64_t _x, uint64_t _x0, bool _x1, uint64_t _x2,
                  const gcd_clause_3_graph &g) -> P0 {
      return f0_impl(f_impl, f0_impl, _x, _x0, _x1, _x2, g);
    };
    return f(x1);
  }

  template <typename P, typename P0, typename F, typename G, typename H,
            typename I, typename J>
    requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &>
  static P0 gcd_clause_3_graph_mut(
                 F &&gcd_graph_equation_3, G &&gcd_graph_equation_4,
                 H &&gcd_graph_refinement_4, I &&gcd_clause_3_graph_equation_3,
                 J &&gcd_clause_3_graph_equation_4, uint64_t x, uint64_t x0,
                 bool x1, uint64_t x2, const gcd_clause_3_graph &x3) {
    auto f_impl =
        [&](auto &_self_f, auto &_self_f0, std::pair<uint64_t, uint64_t>,
            uint64_t, const gcd_graph &g) -> P {
          if (std::holds_alternative<gcd_graph::Gcd_graph_equation_1>(g.v())) {
            const auto &[y] = std::get<gcd_graph::Gcd_graph_equation_1>(g.v());
            return gcd_graph_equation_3(y);
          } else if (std::holds_alternative<gcd_graph::Gcd_graph_equation_2>(
                         g.v())) {
            const auto &[n0] = std::get<gcd_graph::Gcd_graph_equation_2>(g.v());
            return gcd_graph_equation_4(n0);
          } else {
            const auto &[n0, n1, hind] =
                std::get<gcd_graph::Gcd_graph_refinement_3>(g.v());
            return gcd_graph_refinement_4(
                n0, n1, *hind,
                _self_f0(_self_f, _self_f0, n0, n1, n0 + 1 < n1 + 1,
                         gcd_unfold_clause_3(n0, n1, n0 + 1 < n1 + 1), *hind));
          }
        };
    auto f0_impl = [&](auto &_self_f, auto &_self_f0, uint64_t, uint64_t, bool,
                       uint64_t, const gcd_clause_3_graph &g) -> P0 {
      if (std::holds_alternative<
              gcd_clause_3_graph::Gcd_clause_3_graph_equation_1>(g.v())) {
        const auto &[n2, n3, hind] =
            std::get<gcd_clause_3_graph::Gcd_clause_3_graph_equation_1>(g.v());
        return gcd_clause_3_graph_equation_3(
            n2, n3, *hind,
            _self_f(
                _self_f, _self_f0,
                std::make_pair(n2 + 1,
                               crane::saturating_sub<uint64_t>(n3 + 1, n2 + 1)),
                gcd(std::make_pair(
                    n2 + 1, crane::saturating_sub<uint64_t>(n3 + 1, n2 + 1))),
                *hind));
      } else {
        const auto &[n2, n3, hind] =
            std::get<gcd_clause_3_graph::Gcd_clause_3_graph_equation_2>(g.v());
        return gcd_clause_3_graph_equation_4(
            n2, n3, *hind,
            _self_f(
                _self_f, _self_f0,
                std::make_pair(crane::saturating_sub<uint64_t>(n2 + 1, n3 + 1),
                               n3 + 1),
                gcd(std::make_pair(
                    crane::saturating_sub<uint64_t>(n2 + 1, n3 + 1), n3 + 1)),
                *hind));
      }
    };
    auto f = [&](std::pair<uint64_t, uint64_t> _x, uint64_t _x0,
                 const gcd_graph &g) -> P {
      return f_impl(f_impl, f0_impl, _x, _x0, g);
    };
    return f0_impl(f_impl, f0_impl, x, x0, x1, x2, x3);
  }

  template <typename P, typename P0, typename F, typename G, typename H,
            typename I, typename J>
  static P
  gcd_graph_rect(F &&gcd_graph_equation_3, G &&gcd_graph_equation_4,
                 H &&gcd_graph_refinement_4, I &&gcd_clause_3_graph_equation_3,
                 J &&gcd_clause_3_graph_equation_4,
                 std::pair<uint64_t, uint64_t> p, uint64_t n,
                 const gcd_graph &g) {
    return gcd_graph_mut<P, P0>(
        gcd_graph_equation_3, gcd_graph_equation_4, gcd_graph_refinement_4,
        gcd_clause_3_graph_equation_3, gcd_clause_3_graph_equation_4, p, n, g);
  }

  static gcd_graph gcd_graph_correct(std::pair<uint64_t, uint64_t> x);

  template <typename P, typename F, typename G>
  static P gcd_elim(F &&gcd_graph_equation_3, G &&gcd_graph_equation_4,
                    const std::type_identity_t<
                        crane::fn<P(uint64_t, uint64_t,
                                    P)>> &gcd_clause_3_graph_equation_3,
                    const std::type_identity_t<
                        crane::fn<P(uint64_t, uint64_t,
                                    P)>> &gcd_clause_3_graph_equation_4,
                    std::pair<uint64_t, uint64_t> p) {
    return gcd_graph_mut<P, P>(
        gcd_graph_equation_3,
        gcd_graph_equation_4,
        [=](uint64_t, uint64_t, gcd_clause_3_graph, const P &x) {
          const auto &[_, _] = p;
          return x;
        },
        [=, gcd_clause_3_graph_equation_3 = gcd_clause_3_graph_equation_3](
            uint64_t n1, uint64_t n2, gcd_graph, const P &x) {
          const auto &[_, _] = p;
          return gcd_clause_3_graph_equation_3(n1, n2, x);
        },
        [=, gcd_clause_3_graph_equation_4 = gcd_clause_3_graph_equation_4](
            uint64_t n1, uint64_t n2, gcd_graph, const P &x) {
          const auto &[_, _] = p;
          return gcd_clause_3_graph_equation_4(n1, n2, x);
        },
        p,
        gcd(p),
        gcd_graph_correct(p));
  }

  template <typename F, typename G, typename H, typename I>
  static crane::obj
  FunctionalElimination_gcd(F &&gcd_graph_equation_3, G &&gcd_graph_equation_4,
                            H &&gcd_clause_3_graph_equation_3,
                            I &&gcd_clause_3_graph_equation_4,
                            std::pair<uint64_t, uint64_t> p) {
    return gcd_elim(gcd_graph_equation_3, gcd_graph_equation_4,
                    gcd_clause_3_graph_equation_3,
                    gcd_clause_3_graph_equation_4, p);
  }

  struct FunctionalInduction_gcd {
    using fun_ind_prf_ty = crane::fn<gcd_graph(std::pair<uint64_t, uint64_t>)>;

    static crane::fn<gcd_graph(std::pair<uint64_t, uint64_t>)> fun_ind_prf() {
      return gcd_graph_correct;
    }
  };

  static_assert(
      FunctionalInduction<FunctionalInduction_gcd,
                          crane::fn<uint64_t(std::pair<uint64_t, uint64_t>)>>);

  template <typename F>
  static uint64_t collatz_steps_clause_3(uint64_t n, bool refine,
                                         F &&collatz_steps0) {
    if (refine) {
      return collatz_steps0(Nat::div2(n)) + 1;
    }
    return collatz_steps0(3 * n + 1) + 1;
  }

  template <typename F>
  static uint64_t collatz_steps_functional(uint64_t n, F &&collatz_steps0) {
    if (n == 0) {
      return 0;
    }
    uint64_t n0 = n - 1;
    if (n0 == 0) {
      return 0;
    }
    uint64_t n1 = n0 - 1;
    return collatz_steps_clause_3(n1, Nat::even(n1), collatz_steps0);
  }

  static uint64_t collatz_steps(uint64_t x);
  static uint64_t collatz_steps_unfold_clause_3(uint64_t n, bool refine);
  static uint64_t collatz_steps_unfold(uint64_t n);
  struct collatz_steps_graph;
  struct collatz_steps_clause_3_graph;

  struct collatz_steps_graph {
    // TYPES
    struct Collatz_steps_graph_equation_1 {};

    struct Collatz_steps_graph_equation_2 {};

    struct Collatz_steps_graph_refinement_3 {
      uint64_t n;
      std::shared_ptr<collatz_steps_clause_3_graph> hind;
    };

    using variant_t = std::variant<Collatz_steps_graph_equation_1,
                                   Collatz_steps_graph_equation_2,
                                   Collatz_steps_graph_refinement_3>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    collatz_steps_graph() {}

    explicit collatz_steps_graph(Collatz_steps_graph_equation_1 _v) : v_(_v) {}

    explicit collatz_steps_graph(Collatz_steps_graph_equation_2 _v) : v_(_v) {}

    explicit collatz_steps_graph(Collatz_steps_graph_refinement_3 _v)
        : v_(std::move(_v)) {}

    static collatz_steps_graph collatz_steps_graph_equation_1() {
      return collatz_steps_graph(Collatz_steps_graph_equation_1{});
    }

    static collatz_steps_graph collatz_steps_graph_equation_2() {
      return collatz_steps_graph(Collatz_steps_graph_equation_2{});
    }

    static collatz_steps_graph
    collatz_steps_graph_refinement_3(uint64_t n,
                                     collatz_steps_clause_3_graph hind) {
      return collatz_steps_graph(Collatz_steps_graph_refinement_3{
          n, std::make_shared<collatz_steps_clause_3_graph>(std::move(hind))});
    }

    // MANIPULATORS
    ~collatz_steps_graph() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Collatz_steps_graph_refinement_3>(&_v)) {
          if (_alt->hind && _alt->hind.use_count() == 1) {
            _stack.push_back(std::move(_alt->hind));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp =
                crane::any_cast<std::shared_ptr<collatz_steps_graph>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<
                  std::shared_ptr<collatz_steps_clause_3_graph>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<
                      collatz_steps_clause_3_graph::Collatz_steps_clause_3_graph_equation_1>(
                      &_pv)) {
                if (_alt->hind && _alt->hind.use_count() == 1) {
                  _stack.push_back(std::move(_alt->hind));
                }
              }
              if (auto *_alt = std::get_if<
                      collatz_steps_clause_3_graph::Collatz_steps_clause_3_graph_equation_2>(
                      &_pv)) {
                if (_alt->hind && _alt->hind.use_count() == 1) {
                  _stack.push_back(std::move(_alt->hind));
                }
              }
            }
          }
        }
      }
    }

    collatz_steps_graph(const collatz_steps_graph &) = default;
    collatz_steps_graph &operator=(const collatz_steps_graph &) = default;
    collatz_steps_graph(collatz_steps_graph &&) = default;
    collatz_steps_graph &operator=(collatz_steps_graph &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct collatz_steps_clause_3_graph {
    // TYPES
    struct Collatz_steps_clause_3_graph_equation_1 {
      uint64_t n;
      std::shared_ptr<collatz_steps_graph> hind;
    };

    struct Collatz_steps_clause_3_graph_equation_2 {
      uint64_t n;
      std::shared_ptr<collatz_steps_graph> hind;
    };

    using variant_t = std::variant<Collatz_steps_clause_3_graph_equation_1,
                                   Collatz_steps_clause_3_graph_equation_2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    collatz_steps_clause_3_graph() {}

    explicit collatz_steps_clause_3_graph(
        Collatz_steps_clause_3_graph_equation_1 _v) : v_(std::move(_v)) {}

    explicit collatz_steps_clause_3_graph(
        Collatz_steps_clause_3_graph_equation_2 _v) : v_(std::move(_v)) {}

    static collatz_steps_clause_3_graph
    collatz_steps_clause_3_graph_equation_1(uint64_t n,
                                            collatz_steps_graph hind) {
      return collatz_steps_clause_3_graph(
          Collatz_steps_clause_3_graph_equation_1{
              n, std::make_shared<collatz_steps_graph>(std::move(hind))});
    }

    static collatz_steps_clause_3_graph
    collatz_steps_clause_3_graph_equation_2(uint64_t n,
                                            collatz_steps_graph hind) {
      return collatz_steps_clause_3_graph(
          Collatz_steps_clause_3_graph_equation_2{
              n, std::make_shared<collatz_steps_graph>(std::move(hind))});
    }

    // MANIPULATORS
    ~collatz_steps_clause_3_graph() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt =
                std::get_if<Collatz_steps_clause_3_graph_equation_1>(&_v)) {
          if (_alt->hind && _alt->hind.use_count() == 1) {
            _stack.push_back(std::move(_alt->hind));
          }
        }
        if (auto *_alt =
                std::get_if<Collatz_steps_clause_3_graph_equation_2>(&_v)) {
          if (_alt->hind && _alt->hind.use_count() == 1) {
            _stack.push_back(std::move(_alt->hind));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp =
                crane::any_cast<std::shared_ptr<collatz_steps_clause_3_graph>>(
                    &_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp =
                  crane::any_cast<std::shared_ptr<collatz_steps_graph>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<
                      collatz_steps_graph::Collatz_steps_graph_refinement_3>(
                      &_pv)) {
                if (_alt->hind && _alt->hind.use_count() == 1) {
                  _stack.push_back(std::move(_alt->hind));
                }
              }
            }
          }
        }
      }
    }

    collatz_steps_clause_3_graph(const collatz_steps_clause_3_graph &) =
        default;
    collatz_steps_clause_3_graph &operator=(
        const collatz_steps_clause_3_graph &) = default;
    collatz_steps_clause_3_graph(collatz_steps_clause_3_graph &&) = default;
    collatz_steps_clause_3_graph &operator=(collatz_steps_clause_3_graph &&) =
        default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename P0, typename F>
  static P collatz_steps_graph_mut(
      const P &collatz_steps_graph_equation_3,
      const P &collatz_steps_graph_equation_4,
      F &&collatz_steps_graph_refinement_4,
      const std::type_identity_t<
          crane::fn<P0(uint64_t, collatz_steps_graph,
                       P)>> &collatz_steps_clause_3_graph_equation_3,
      const std::type_identity_t<
          crane::fn<P0(uint64_t, collatz_steps_graph,
                       P)>> &collatz_steps_clause_3_graph_equation_4,
      uint64_t x, uint64_t x0, const collatz_steps_graph &x1) {
    auto f_impl = [&](auto &_self_f, auto &_self_f0, uint64_t, uint64_t,
                      const collatz_steps_graph &c) -> P {
      if (std::holds_alternative<
              collatz_steps_graph::Collatz_steps_graph_equation_1>(c.v())) {
        return collatz_steps_graph_equation_3;
      } else if (
          std::holds_alternative<
              collatz_steps_graph::Collatz_steps_graph_equation_2>(c.v())) {
        return collatz_steps_graph_equation_4;
      } else {
        const auto &[n1, hind] =
            std::get<collatz_steps_graph::Collatz_steps_graph_refinement_3>(
                c.v());
        return collatz_steps_graph_refinement_4(
            n1, *hind,
            _self_f0(_self_f, _self_f0, n1, Nat::even(n1),
                     collatz_steps_unfold_clause_3(n1, Nat::even(n1)), *hind));
      }
    };
    auto f0_impl = [&](auto &_self_f, auto &_self_f0, uint64_t, bool, uint64_t,
                       const collatz_steps_clause_3_graph &c) -> P0 {
      if (std::holds_alternative<
              collatz_steps_clause_3_graph::Collatz_steps_clause_3_graph_equation_1>(
              c.v())) {
        const auto &[n1, hind] = std::get<
            collatz_steps_clause_3_graph::Collatz_steps_clause_3_graph_equation_1>(
            c.v());
        return collatz_steps_clause_3_graph_equation_3(
            n1, *hind, _self_f(_self_f, _self_f0, Nat::div2(n1),
                               collatz_steps(Nat::div2(n1)), *hind));
      } else {
        const auto &[n1, hind] = std::get<
            collatz_steps_clause_3_graph::Collatz_steps_clause_3_graph_equation_2>(
            c.v());
        return collatz_steps_clause_3_graph_equation_4(
            n1, *hind, _self_f(_self_f, _self_f0, 3 * n1 + 1,
                               collatz_steps(3 * n1 + 1), *hind));
      }
    };
    auto f = [&](const collatz_steps_graph &c) -> P {
      return f_impl(f_impl, f0_impl, x, x0, c);
    };
    auto f0 = [&](uint64_t _x, bool _x0, uint64_t _x1,
                  const collatz_steps_clause_3_graph &c) -> P0 {
      return f0_impl(f_impl, f0_impl, _x, _x0, _x1, c);
    };
    return f(x1);
  }

  template <typename P, typename P0, typename F, typename G, typename H>
  static P0
  collatz_steps_clause_3_graph_mut(const P &collatz_steps_graph_equation_3,
                                   const P &collatz_steps_graph_equation_4,
                                   F &&collatz_steps_graph_refinement_4,
                                   G &&collatz_steps_clause_3_graph_equation_3,
                                   H &&collatz_steps_clause_3_graph_equation_4,
                                   uint64_t x, bool x0, uint64_t x1,
                                   const collatz_steps_clause_3_graph &x2) {
    auto f_impl = [&](auto &_self_f, auto &_self_f0, uint64_t, uint64_t,
                      const collatz_steps_graph &c) -> P {
      if (std::holds_alternative<
              collatz_steps_graph::Collatz_steps_graph_equation_1>(c.v())) {
        return collatz_steps_graph_equation_3;
      } else if (
          std::holds_alternative<
              collatz_steps_graph::Collatz_steps_graph_equation_2>(c.v())) {
        return collatz_steps_graph_equation_4;
      } else {
        const auto &[n1, hind] =
            std::get<collatz_steps_graph::Collatz_steps_graph_refinement_3>(
                c.v());
        return collatz_steps_graph_refinement_4(
            n1, *hind,
            _self_f0(_self_f, _self_f0, n1, Nat::even(n1),
                     collatz_steps_unfold_clause_3(n1, Nat::even(n1)), *hind));
      }
    };
    auto f0_impl = [&](auto &_self_f, auto &_self_f0, uint64_t, bool, uint64_t,
                       const collatz_steps_clause_3_graph &c) -> P0 {
      if (std::holds_alternative<
              collatz_steps_clause_3_graph::Collatz_steps_clause_3_graph_equation_1>(
              c.v())) {
        const auto &[n1, hind] = std::get<
            collatz_steps_clause_3_graph::Collatz_steps_clause_3_graph_equation_1>(
            c.v());
        return collatz_steps_clause_3_graph_equation_3(
            n1, *hind, _self_f(_self_f, _self_f0, Nat::div2(n1),
                               collatz_steps(Nat::div2(n1)), *hind));
      } else {
        const auto &[n1, hind] = std::get<
            collatz_steps_clause_3_graph::Collatz_steps_clause_3_graph_equation_2>(
            c.v());
        return collatz_steps_clause_3_graph_equation_4(
            n1, *hind, _self_f(_self_f, _self_f0, 3 * n1 + 1,
                               collatz_steps(3 * n1 + 1), *hind));
      }
    };
    auto f = [&](uint64_t _x, uint64_t _x0, const collatz_steps_graph &c) -> P {
      return f_impl(f_impl, f0_impl, _x, _x0, c);
    };
    return f0_impl(f_impl, f0_impl, x, x0, x1, x2);
  }

  template <typename P, typename P0, typename F, typename G, typename H>
  static P collatz_steps_graph_rect(const P &collatz_steps_graph_equation_3,
                                    const P &collatz_steps_graph_equation_4,
                                    F &&collatz_steps_graph_refinement_4,
                                    G &&collatz_steps_clause_3_graph_equation_3,
                                    H &&collatz_steps_clause_3_graph_equation_4,
                                    uint64_t n, uint64_t n0,
                                    const collatz_steps_graph &c) {
    return collatz_steps_graph_mut<P, P0>(
        collatz_steps_graph_equation_3, collatz_steps_graph_equation_4,
        collatz_steps_graph_refinement_4,
        collatz_steps_clause_3_graph_equation_3,
        collatz_steps_clause_3_graph_equation_4, n, n0, c);
  }

  static collatz_steps_graph collatz_steps_graph_correct(uint64_t x);

  template <typename P>
  static P
  collatz_steps_elim(
      const P &collatz_steps_graph_equation_3,
      const P &collatz_steps_graph_equation_4,
      const std::type_identity_t<crane::fn<P(uint64_t,
                                             P)>> &collatz_steps_clause_3_graph_equation_3,
      const std::type_identity_t<crane::fn<P(uint64_t,
                                             P)>> &collatz_steps_clause_3_graph_equation_4,
      uint64_t n) {
    return collatz_steps_graph_mut<P, P>(
        collatz_steps_graph_equation_3,
        collatz_steps_graph_equation_4,
        [](uint64_t, collatz_steps_clause_3_graph, const P &x) { return x; },
        [=, collatz_steps_clause_3_graph_equation_3 =
             collatz_steps_clause_3_graph_equation_3](
            uint64_t n0, collatz_steps_graph,
            const P &x) {
          return collatz_steps_clause_3_graph_equation_3(n0, x);
        },
        [=, collatz_steps_clause_3_graph_equation_4 =
             collatz_steps_clause_3_graph_equation_4](
            uint64_t n0, collatz_steps_graph,
            const P &x) {
          return collatz_steps_clause_3_graph_equation_4(n0, x);
        },
        n,
        collatz_steps(n),
        collatz_steps_graph_correct(n));
  }

  template <typename F, typename G>
  static crane::obj FunctionalElimination_collatz_steps(
      crane::obj collatz_steps_graph_equation_3,
      crane::obj collatz_steps_graph_equation_4,
      F &&collatz_steps_clause_3_graph_equation_3,
      G &&collatz_steps_clause_3_graph_equation_4, uint64_t n) {
    return collatz_steps_elim(collatz_steps_graph_equation_3,
                              collatz_steps_graph_equation_4,
                              collatz_steps_clause_3_graph_equation_3,
                              collatz_steps_clause_3_graph_equation_4, n);
  }

  struct FunctionalInduction_collatz_steps {
    using fun_ind_prf_ty = crane::fn<collatz_steps_graph(uint64_t)>;

    static crane::fn<collatz_steps_graph(uint64_t)> fun_ind_prf() {
      return collatz_steps_graph_correct;
    }
  };

  static_assert(FunctionalInduction<FunctionalInduction_collatz_steps,
                                    crane::fn<uint64_t(uint64_t)>>);
  static inline const uint64_t test_gcd =
      gcd(std::make_pair(UINT64_C(12), UINT64_C(8)));
  static inline const uint64_t test_collatz = collatz_steps(6);
};
