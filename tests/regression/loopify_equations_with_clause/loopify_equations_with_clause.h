#pragma once
/// @file
/// Well-founded recursion through an `Equations` clause helper.
///
/// A `with` clause makes `Equations` generate a helper, `zeros_clause_2`, that
/// the functional passes the recursion to as an argument. The knot `Ml_knot`
/// ties is then read in the helper's body, which it instantiates where the
/// functional calls it: `zeros` recurses by calling itself, and is loopified as
/// `plain` is, over a list deeper than the C++ stack.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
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

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  template <typename U>
    requires crane_convertible<A, const U &>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
          }
        }()) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct LoopifyEquationsWithClause {
  template <typename F>
  static uint64_t zeros_clause_2(uint64_t, bool refine,
                                 const List<uint64_t> &xs, F &&zeros0) {
    if (refine) {
      return zeros0(xs) + 1;
    }
    return zeros0(xs);
  }

  template <typename F>
  static uint64_t zeros_functional(const List<uint64_t> &l, F &&zeros0) {
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      return 0;
    }
    const auto &[n, l0] = std::get<List<uint64_t>::Cons>(l.v());
    return zeros_clause_2(n, n == 0, *l0, zeros0);
  }

  static uint64_t zeros(const List<uint64_t> &x);
  static uint64_t zeros_unfold_clause_2(uint64_t _x, bool refine,
                                        const List<uint64_t> &xs);
  static uint64_t zeros_unfold(const List<uint64_t> &l);
  struct zeros_graph;
  struct zeros_clause_2_graph;

  struct zeros_graph {
    // TYPES
    struct Zeros_graph_equation_1 {};

    struct Zeros_graph_refinement_2 {
      uint64_t x;
      List<uint64_t> xs;
      std::shared_ptr<zeros_clause_2_graph> hind;
    };

    using variant_t =
        std::variant<Zeros_graph_equation_1, Zeros_graph_refinement_2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    zeros_graph() {}

    explicit zeros_graph(Zeros_graph_equation_1 _v) : v_(_v) {}

    explicit zeros_graph(Zeros_graph_refinement_2 _v) : v_(std::move(_v)) {}

    static zeros_graph zeros_graph_equation_1() {
      return zeros_graph(Zeros_graph_equation_1{});
    }

    static zeros_graph zeros_graph_refinement_2(uint64_t x, List<uint64_t> xs,
                                                zeros_clause_2_graph hind) {
      return zeros_graph(Zeros_graph_refinement_2{
          x, std::move(xs),
          std::make_shared<zeros_clause_2_graph>(std::move(hind))});
    }

    // MANIPULATORS
    ~zeros_graph() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Zeros_graph_refinement_2>(&_v)) {
          if (_alt->hind && _alt->hind.use_count() == 1) {
            _stack.push_back(std::move(_alt->hind));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<zeros_graph>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp =
                  crane::any_cast<std::shared_ptr<zeros_clause_2_graph>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<
                      zeros_clause_2_graph::Zeros_clause_2_graph_equation_1>(
                      &_pv)) {
                if (_alt->hind && _alt->hind.use_count() == 1) {
                  _stack.push_back(std::move(_alt->hind));
                }
              }
              if (auto *_alt = std::get_if<
                      zeros_clause_2_graph::Zeros_clause_2_graph_equation_2>(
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

    zeros_graph(const zeros_graph &) = default;
    zeros_graph &operator=(const zeros_graph &) = default;
    zeros_graph(zeros_graph &&) = default;
    zeros_graph &operator=(zeros_graph &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct zeros_clause_2_graph {
    // TYPES
    struct Zeros_clause_2_graph_equation_1 {
      uint64_t x;
      List<uint64_t> xs;
      std::shared_ptr<zeros_graph> hind;
    };

    struct Zeros_clause_2_graph_equation_2 {
      uint64_t x;
      List<uint64_t> xs;
      std::shared_ptr<zeros_graph> hind;
    };

    using variant_t = std::variant<Zeros_clause_2_graph_equation_1,
                                   Zeros_clause_2_graph_equation_2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    zeros_clause_2_graph() {}

    explicit zeros_clause_2_graph(Zeros_clause_2_graph_equation_1 _v)
        : v_(std::move(_v)) {}

    explicit zeros_clause_2_graph(Zeros_clause_2_graph_equation_2 _v)
        : v_(std::move(_v)) {}

    static zeros_clause_2_graph
    zeros_clause_2_graph_equation_1(uint64_t x, List<uint64_t> xs,
                                    zeros_graph hind) {
      return zeros_clause_2_graph(Zeros_clause_2_graph_equation_1{
          x, std::move(xs), std::make_shared<zeros_graph>(std::move(hind))});
    }

    static zeros_clause_2_graph
    zeros_clause_2_graph_equation_2(uint64_t x, List<uint64_t> xs,
                                    zeros_graph hind) {
      return zeros_clause_2_graph(Zeros_clause_2_graph_equation_2{
          x, std::move(xs), std::make_shared<zeros_graph>(std::move(hind))});
    }

    // MANIPULATORS
    ~zeros_clause_2_graph() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Zeros_clause_2_graph_equation_1>(&_v)) {
          if (_alt->hind && _alt->hind.use_count() == 1) {
            _stack.push_back(std::move(_alt->hind));
          }
        }
        if (auto *_alt = std::get_if<Zeros_clause_2_graph_equation_2>(&_v)) {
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
                crane::any_cast<std::shared_ptr<zeros_clause_2_graph>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp =
                  crane::any_cast<std::shared_ptr<zeros_graph>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt =
                      std::get_if<zeros_graph::Zeros_graph_refinement_2>(&_pv)) {
                if (_alt->hind && _alt->hind.use_count() == 1) {
                  _stack.push_back(std::move(_alt->hind));
                }
              }
            }
          }
        }
      }
    }

    zeros_clause_2_graph(const zeros_clause_2_graph &) = default;
    zeros_clause_2_graph &operator=(const zeros_clause_2_graph &) = default;
    zeros_clause_2_graph(zeros_clause_2_graph &&) = default;
    zeros_clause_2_graph &operator=(zeros_clause_2_graph &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename P0, typename F>
  static P
  zeros_graph_mut(P zeros_graph_equation_2, F &&zeros_graph_refinement_3,
                  std::type_identity_t<
                      crane::fn<P0(uint64_t, List<uint64_t>, zeros_graph,
                                   P)>> zeros_clause_2_graph_equation_3,
                  std::type_identity_t<
                      crane::fn<P0(uint64_t, List<uint64_t>, zeros_graph,
                                   P)>> zeros_clause_2_graph_equation_4,
                  const List<uint64_t> &x, uint64_t x0, const zeros_graph &x1) {
    auto f_impl = [&](auto &_self_f, auto &_self_f0, const List<uint64_t> &,
                      uint64_t, const zeros_graph &z) -> P {
      if (std::holds_alternative<zeros_graph::Zeros_graph_equation_1>(z.v())) {
        return zeros_graph_equation_2;
      } else {
        const auto &[x2, xs, hind] =
            std::get<zeros_graph::Zeros_graph_refinement_2>(z.v());
        return zeros_graph_refinement_3(
            x2, xs, *hind,
            _self_f0(_self_f, _self_f0, x2, x2 == 0, xs,
                     zeros_unfold_clause_2(x2, x2 == 0, xs), *hind));
      }
    };
    auto f0_impl = [&](auto &_self_f, auto &_self_f0, uint64_t, bool,
                       const List<uint64_t> &, uint64_t,
                       const zeros_clause_2_graph &z) -> P0 {
      if (std::holds_alternative<
              zeros_clause_2_graph::Zeros_clause_2_graph_equation_1>(z.v())) {
        const auto &[x2, xs0, hind] =
            std::get<zeros_clause_2_graph::Zeros_clause_2_graph_equation_1>(
                z.v());
        return zeros_clause_2_graph_equation_3(
            x2, xs0, *hind, _self_f(_self_f, _self_f0, xs0, zeros(xs0), *hind));
      } else {
        const auto &[x2, xs0, hind] =
            std::get<zeros_clause_2_graph::Zeros_clause_2_graph_equation_2>(
                z.v());
        return zeros_clause_2_graph_equation_4(
            x2, xs0, *hind, _self_f(_self_f, _self_f0, xs0, zeros(xs0), *hind));
      }
    };
    auto f = [&](const List<uint64_t> &_x, const zeros_graph &z) -> P {
      return f_impl(f_impl, f0_impl, _x, x0, z);
    };
    auto f0 = [&](uint64_t _x, bool _x0, const List<uint64_t> &_x1,
                  uint64_t _x2,
                  const zeros_clause_2_graph &z) -> P0 {
      return f0_impl(f_impl, f0_impl, _x, _x0, _x1, _x2, z);
    };
    return f(x, x1);
  }

  template <typename P, typename P0, typename F, typename G, typename H>
  static P0 zeros_clause_2_graph_mut(
      P zeros_graph_equation_2, F &&zeros_graph_refinement_3,
      G &&zeros_clause_2_graph_equation_3, H &&zeros_clause_2_graph_equation_4,
      uint64_t x, bool x0, const List<uint64_t> &x1, uint64_t x2,
      const zeros_clause_2_graph &x3) {
    auto f_impl = [&](auto &_self_f, auto &_self_f0, const List<uint64_t> &,
                      uint64_t, const zeros_graph &z) -> P {
      if (std::holds_alternative<zeros_graph::Zeros_graph_equation_1>(z.v())) {
        return zeros_graph_equation_2;
      } else {
        const auto &[x4, xs, hind] =
            std::get<zeros_graph::Zeros_graph_refinement_2>(z.v());
        return zeros_graph_refinement_3(
            x4, xs, *hind,
            _self_f0(_self_f, _self_f0, x4, x4 == 0, xs,
                     zeros_unfold_clause_2(x4, x4 == 0, xs), *hind));
      }
    };
    auto f0_impl = [&](auto &_self_f, auto &_self_f0, uint64_t, bool,
                       const List<uint64_t> &, uint64_t,
                       const zeros_clause_2_graph &z) -> P0 {
      if (std::holds_alternative<
              zeros_clause_2_graph::Zeros_clause_2_graph_equation_1>(z.v())) {
        const auto &[x4, xs0, hind] =
            std::get<zeros_clause_2_graph::Zeros_clause_2_graph_equation_1>(
                z.v());
        return zeros_clause_2_graph_equation_3(
            x4, xs0, *hind, _self_f(_self_f, _self_f0, xs0, zeros(xs0), *hind));
      } else {
        const auto &[x4, xs0, hind] =
            std::get<zeros_clause_2_graph::Zeros_clause_2_graph_equation_2>(
                z.v());
        return zeros_clause_2_graph_equation_4(
            x4, xs0, *hind, _self_f(_self_f, _self_f0, xs0, zeros(xs0), *hind));
      }
    };
    auto f =
        [&](const List<uint64_t> &_x, uint64_t _x0, const zeros_graph &z) -> P {
          return f_impl(f_impl, f0_impl, _x, _x0, z);
        };
    return f0_impl(f_impl, f0_impl, x, x0, x1, x2, x3);
  }

  template <typename P, typename P0, typename F, typename G, typename H>
  static P
  zeros_graph_rect(P zeros_graph_equation_2, F &&zeros_graph_refinement_3,
                   G &&zeros_clause_2_graph_equation_3,
                   H &&zeros_clause_2_graph_equation_4, const List<uint64_t> &l,
                   uint64_t n, const zeros_graph &z) {
    return zeros_graph_mut<P, P0>(std::move(zeros_graph_equation_2),
                                  zeros_graph_refinement_3,
                                  zeros_clause_2_graph_equation_3,
                                  zeros_clause_2_graph_equation_4, l, n, z);
  }

  static zeros_graph zeros_graph_correct(const List<uint64_t> &x);

  template <typename P>
  static P
  zeros_elim(P zeros_graph_equation_2,
             const std::type_identity_t<
                 crane::fn<P(uint64_t, List<uint64_t>,
                             P)>> &zeros_clause_2_graph_equation_3,
             const std::type_identity_t<
                 crane::fn<P(uint64_t, List<uint64_t>,
                             P)>> &zeros_clause_2_graph_equation_4,
             const List<uint64_t> &l) {
    return zeros_graph_mut<P, P>(
        std::move(zeros_graph_equation_2),
        [](uint64_t, List<uint64_t>, zeros_clause_2_graph, const P &x) {
          return x;
        },
        [=, zeros_clause_2_graph_equation_3 = zeros_clause_2_graph_equation_3](
            uint64_t x, const List<uint64_t> &xs, zeros_graph,
            const P &x0) { return zeros_clause_2_graph_equation_3(x, xs, x0); },
        [=, zeros_clause_2_graph_equation_4 = zeros_clause_2_graph_equation_4](
            uint64_t x, const List<uint64_t> &xs, zeros_graph,
            const P &x0) { return zeros_clause_2_graph_equation_4(x, xs, x0); },
        l,
        zeros(l),
        zeros_graph_correct(l));
  }

  template <typename F, typename G>
  static crane::obj FunctionalElimination_zeros(
      crane::obj zeros_graph_equation_2, F &&zeros_clause_2_graph_equation_3,
      G &&zeros_clause_2_graph_equation_4, const List<uint64_t> &l) {
    return zeros_elim(zeros_graph_equation_2, zeros_clause_2_graph_equation_3,
                      zeros_clause_2_graph_equation_4, l);
  }

  struct FunctionalInduction_zeros {
    using fun_ind_prf_ty = crane::fn<zeros_graph(List<uint64_t>)>;

    static crane::fn<zeros_graph(List<uint64_t>)> fun_ind_prf() {
      return zeros_graph_correct;
    }
  };

  static_assert(FunctionalInduction<FunctionalInduction_zeros,
                                    crane::fn<uint64_t(List<uint64_t>)>>);

  template <typename F>
  static uint64_t plain_functional(const List<uint64_t> &l, F &&plain0) {
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      return 0;
    }
    const auto &[n, l0] = std::get<List<uint64_t>::Cons>(l.v());
    return n + plain0(*l0);
  }

  static uint64_t plain(const List<uint64_t> &x);
  static uint64_t plain_unfold(const List<uint64_t> &l);

  struct plain_graph {
    // TYPES
    struct Plain_graph_equation_1 {};

    struct Plain_graph_equation_2 {
      uint64_t x;
      List<uint64_t> xs;
      std::shared_ptr<plain_graph> hind;
    };

    using variant_t =
        std::variant<Plain_graph_equation_1, Plain_graph_equation_2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    plain_graph() {}

    explicit plain_graph(Plain_graph_equation_1 _v) : v_(_v) {}

    explicit plain_graph(Plain_graph_equation_2 _v) : v_(std::move(_v)) {}

    static plain_graph plain_graph_equation_1() {
      return plain_graph(Plain_graph_equation_1{});
    }

    static plain_graph
    plain_graph_equation_2(uint64_t x, List<uint64_t> xs,
                           crane::shared_child_slot<plain_graph> hind) {
      return plain_graph(Plain_graph_equation_2{x, std::move(xs), hind.take()});
    }

    // MANIPULATORS
    ~plain_graph() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<plain_graph> {
        if (auto *_alt = std::get_if<Plain_graph_equation_2>(&_v)) {
          if (_alt->hind && _alt->hind.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->hind);
          }
        }
        return nullptr;
      };
      std::shared_ptr<plain_graph> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    plain_graph(const plain_graph &) = default;
    plain_graph &operator=(const plain_graph &) = default;
    plain_graph(plain_graph &&) = default;
    plain_graph &operator=(plain_graph &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
  static P
  plain_graph_rect(P plain_graph_equation_3, F &&plain_graph_equation_4,
                   const List<uint64_t> &_x, uint64_t _x0,
                   const plain_graph &p) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const plain_graph *p;
      uint64_t _x0;
      const List<uint64_t> *_x;
    };

    struct _after_plain_graph_rect {
      uint64_t x;
      List<uint64_t> xs;
      std::shared_ptr<plain_graph> hind;
    };

    using _frame = std::variant<_call, _after_plain_graph_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&p, _x0, &_x});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const plain_graph &p = *std::get<_call>(_popped).p;
        const List<uint64_t> &_x = *std::get<_call>(_popped)._x;
        auto [_, _x0, _] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<plain_graph::Plain_graph_equation_1>(p.v())) {
          _result = plain_graph_equation_3;
        } else {
          const auto &[x, xs, hind] =
              std::get<plain_graph::Plain_graph_equation_2>(p.v());
          _stack.emplace_back(_after_plain_graph_rect{x, xs, hind});
          _stack.emplace_back(_call{hind.get(), plain(xs), &xs});
        }
      } else {
        auto [x, xs, hind] =
            std::move(std::get<_after_plain_graph_rect>(_popped));
        _stack.pop_back();
        _result = plain_graph_equation_4(x, xs, *hind, std::move(_result));
      }
    }
    return _result;
  }

  static plain_graph plain_graph_correct(const List<uint64_t> &x);

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, uint64_t &, List<uint64_t> &, P &&>
  static P plain_elim(P plain_graph_equation_3, F &&plain_graph_equation_4,
                      const List<uint64_t> &l) {
    uint64_t _x0 = plain(l);
    const plain_graph &p = plain_graph_correct(l);

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const plain_graph *p;
      uint64_t _x0;
      const List<uint64_t> *_x;
    };

    struct _after_f {
      uint64_t x;
      List<uint64_t> xs;
    };

    using _frame = std::variant<_call, _after_f>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&p, _x0, &l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const plain_graph &p = *std::get<_call>(_popped).p;
        const List<uint64_t> &l = *std::get<_call>(_popped)._x;
        auto [_, _x0, _] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<plain_graph::Plain_graph_equation_1>(p.v())) {
          _result = plain_graph_equation_3;
        } else {
          const auto &[x, xs, hind] =
              std::get<plain_graph::Plain_graph_equation_2>(p.v());
          _stack.emplace_back(_after_f{x, xs});
          _stack.emplace_back(_call{hind.get(), plain(xs), &xs});
        }
      } else {
        auto [x, xs] = std::move(std::get<_after_f>(_popped));
        _stack.pop_back();
        _result = plain_graph_equation_4(x, xs, std::move(_result));
      }
    }
    return _result;
  }

  template <typename F>
  static crane::obj
  FunctionalElimination_plain(crane::obj plain_graph_equation_3,
                              F &&plain_graph_equation_4,
                              const List<uint64_t> &l) {
    return plain_elim(plain_graph_equation_3, plain_graph_equation_4, l);
  }

  struct FunctionalInduction_plain {
    using fun_ind_prf_ty = crane::fn<plain_graph(List<uint64_t>)>;

    static crane::fn<plain_graph(List<uint64_t>)> fun_ind_prf() {
      return plain_graph_correct;
    }
  };

  static_assert(FunctionalInduction<FunctionalInduction_plain,
                                    crane::fn<uint64_t(List<uint64_t>)>>);
};
