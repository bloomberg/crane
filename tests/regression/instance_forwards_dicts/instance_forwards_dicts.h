#pragma once
/// @file
/// An instance of a singleton class whose body forwards every one of its own
/// dictionaries to a mutual fixpoint taking the same ones: the static method
/// must pass them all, as Vellvm's `TFunctor_exp` does with `ft_exp`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

template <typename I, typename T>
concept Endo = requires {
  { I::endo(std::declval<T>()) } -> std::convertible_to<T>;
};
template <typename I>
concept TFunctor = requires {
  typename I::template T<crane::obj>;
  {
    I::template tfmap<crane::obj, crane::obj>(
        std::declval<crane::fn<crane::obj(crane::obj)>>(),
        std::declval<typename I::template T<crane::obj>>())
  } -> std::convertible_to<typename I::template T<crane::obj>>;
};

struct InstanceForwardsDicts {
  template <typename EndoI, typename T>
    requires Endo<EndoI, T>
  static T endo(const T &x) {
    return EndoI::endo(x);
  }

  template <TFunctor TFunctorI, typename U, typename V, typename F0>
  static typename TFunctorI::template T<V>
  tfmap(F0 &&f, typename TFunctorI::template T<U> x) {
    return TFunctorI::template tfmap<U, V>(f, std::move(x));
  }

  enum class Tag { A, B };

  template <typename P> static P tag_rect(P f, P f0, Tag t) {
    switch (t) {
    case Tag::A: {
      return f;
    }
    case Tag::B: {
      return f0;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P tag_rec(P f, P f0, Tag t) {
    return tag_rect<P>(std::move(f), std::move(f0), t);
  }

  enum class Op { C, D };

  template <typename P> static P op_rect(P f, P f0, Op o) {
    switch (o) {
    case Op::C: {
      return f;
    }
    case Op::D: {
      return f0;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P op_rec(P f, P f0, Op o) {
    return op_rect<P>(std::move(f), std::move(f0), o);
  }

  enum class Cmp { E, F };

  template <typename P> static P cmp_rect(P f, P f0, Cmp c) {
    switch (c) {
    case Cmp::E: {
      return f;
    }
    case Cmp::F: {
      return f0;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P cmp_rec(P f, P f0, Cmp c) {
    return cmp_rect<P>(std::move(f), std::move(f0), c);
  }

  enum class Flag { G, H };

  template <typename P> static P flag_rect(P f, P f0, Flag f1) {
    switch (f1) {
    case Flag::G: {
      return f;
    }
    case Flag::H: {
      return f0;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P flag_rec(P f, P f0, Flag f1) {
    return flag_rect<P>(std::move(f), std::move(f0), f1);
  }

  template <typename T> struct exp;
  template <typename T> struct meta;

  template <typename T> struct exp {
    // TYPES
    struct Lit {
      Tag a0;
      T a1;
    };

    struct Ops {
      Op a0;
      Cmp a1;
      Flag a2;
    };

    struct Neg {
      uint64_t a0;
      std::shared_ptr<exp<T>> a1;
    };

    struct EMeta {
      std::shared_ptr<meta<T>> a0;
    };

    using variant_t = std::variant<Lit, Ops, Neg, EMeta>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    exp() {}

    explicit exp(Lit _v) : v_(std::move(_v)) {}

    explicit exp(Ops _v) : v_(std::move(_v)) {}

    explicit exp(Neg _v) : v_(std::move(_v)) {}

    explicit exp(EMeta _v) : v_(std::move(_v)) {}

    template <typename CraneU>
    exp(const exp<CraneU> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename exp<CraneU>::Lit>(_other.v())) {
              const auto &[a0, a1] =
                  std::get<typename exp<CraneU>::Lit>(_other.v());
              return Lit{a0, [&]() -> T {
                if constexpr (crane_convertible<T, const CraneU &>) {
                  return crane_convert<T>(a1);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else if (std::holds_alternative<typename exp<CraneU>::Ops>(
                           _other.v())) {
              const auto &[a0, a1, a2] =
                  std::get<typename exp<CraneU>::Ops>(_other.v());
              return Ops{a0, a1, a2};
            } else if (std::holds_alternative<typename exp<CraneU>::Neg>(
                           _other.v())) {
              const auto &[a0, a1] =
                  std::get<typename exp<CraneU>::Neg>(_other.v());
              return Neg{
                  a0, a1 ? std::make_shared<exp<T>>(crane_convert<exp<T>>(*a1))
                         : nullptr};
            } else {
              const auto &[a0] =
                  std::get<typename exp<CraneU>::EMeta>(_other.v());
              return EMeta{
                  a0 ? std::make_shared<meta<T>>(crane_convert<meta<T>>(*a0))
                     : nullptr};
            }
          }()) {}

    static exp<T> lit(Tag a0, T a1) { return exp<T>(Lit{a0, std::move(a1)}); }

    static exp<T> ops(Op a0, Cmp a1, Flag a2) {
      return exp<T>(Ops{a0, a1, a2});
    }

    static exp<T> neg(uint64_t a0, crane::shared_child_slot<exp<T>> a1) {
      return exp<T>(Neg{a0, a1.take()});
    }

    static exp<T> emeta(meta<T> a0) {
      return exp<T>(EMeta{std::make_shared<meta<T>>(std::move(a0))});
    }

    // MANIPULATORS
    ~exp() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Neg>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<EMeta>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<exp<T>>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<meta<T>>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<typename meta<T>::MExp>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
              }
            }
          }
        }
      }
    }

    exp(const exp &) = default;
    exp &operator=(const exp &) = default;
    exp(exp &&) = default;
    exp &operator=(exp &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T> struct meta {
    // TYPES
    struct MNull {};

    struct MExp {
      std::shared_ptr<exp<T>> a0;
    };

    using variant_t = std::variant<MNull, MExp>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    meta() {}

    explicit meta(MNull _v) : v_(_v) {}

    explicit meta(MExp _v) : v_(std::move(_v)) {}

    template <typename CraneU>
    meta(const meta<CraneU> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename meta<CraneU>::MNull>(_other.v())) {
              return MNull{};
            } else {
              const auto &[a0] =
                  std::get<typename meta<CraneU>::MExp>(_other.v());
              return MExp{
                  a0 ? std::make_shared<exp<T>>(crane_convert<exp<T>>(*a0))
                     : nullptr};
            }
          }()) {}

    static meta<T> mnull() { return meta<T>(MNull{}); }

    static meta<T> mexp(exp<T> a0) {
      return meta<T>(MExp{std::make_shared<exp<T>>(std::move(a0))});
    }

    // MANIPULATORS
    ~meta() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<MExp>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<meta<T>>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<exp<T>>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<typename exp<T>::Neg>(&_pv)) {
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
              }
              if (auto *_alt = std::get_if<typename exp<T>::EMeta>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
              }
            }
          }
        }
      }
    }

    meta(const meta &) = default;
    meta &operator=(const meta &) = default;
    meta(meta &&) = default;
    meta &operator=(meta &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T, typename P, typename F0, typename F1, typename F2,
            typename F3>
    requires std::is_invocable_r_v<P, F0 &, const Tag &, const T &> &&
             std::is_invocable_r_v<P, F1 &, const Op &, const Cmp &,
                                   const Flag &>
  static P exp_rect(F0 &&f, F1 &&f0, F2 &&f1, F3 &&f2, const exp<T> &e) {
    if (std::holds_alternative<typename exp<T>::Lit>(e.v())) {
      const auto &[t, y] = std::get<typename exp<T>::Lit>(e.v());
      return f(t, y);
    } else if (std::holds_alternative<typename exp<T>::Ops>(e.v())) {
      const auto &[o, c, f3] = std::get<typename exp<T>::Ops>(e.v());
      return f0(o, c, f3);
    } else if (std::holds_alternative<typename exp<T>::Neg>(e.v())) {
      const auto &[n, e2] = std::get<typename exp<T>::Neg>(e.v());
      return f1(n, *e2, exp_rect<T, P>(f, f0, f1, f2, *e2));
    } else {
      const auto &[m] = std::get<typename exp<T>::EMeta>(e.v());
      return f2(*m);
    }
  }

  template <typename T, typename P, typename F0, typename F1, typename F2,
            typename F3>
  static P exp_rec(F0 &&f, F1 &&f0, F2 &&f1, F3 &&f2, const exp<T> &e) {
    return exp_rect<T, P>(f, f0, f1, f2, e);
  }

  template <typename T, typename P, typename F1>
  static P meta_rect(P f, F1 &&f0, const meta<T> &m) {
    if (std::holds_alternative<typename meta<T>::MNull>(m.v())) {
      return f;
    } else {
      const auto &[e] = std::get<typename meta<T>::MExp>(m.v());
      return f0(*e);
    }
  }

  template <typename T, typename P, typename F1>
  static P meta_rec(P f, F1 &&f0, const meta<T> &m) {
    return meta_rect<T, P>(std::move(f), f0, m);
  }

  template <typename EndoI, typename EndoI0, typename EndoI1, typename EndoI2,
            typename EndoI3, typename U, typename V, typename F0>
    requires Endo<EndoI, Flag> && Endo<EndoI0, Cmp> && Endo<EndoI1, Op> &&
             Endo<EndoI2, uint64_t> && Endo<EndoI3, Tag> &&
             std::is_invocable_r_v<V, F0 &, const U &>
  static exp<V> ft_exp(F0 &&f, const exp<U> &e) {
    if (std::holds_alternative<typename exp<U>::Lit>(e.v())) {
      const auto &[t, x] = std::get<typename exp<U>::Lit>(e.v());
      return exp<V>::lit(EndoI3::endo(t), f(x));
    } else if (std::holds_alternative<typename exp<U>::Ops>(e.v())) {
      const auto &[a, b, c] = std::get<typename exp<U>::Ops>(e.v());
      return exp<V>::ops(EndoI1::endo(a), EndoI0::endo(b), EndoI::endo(c));
    } else if (std::holds_alternative<typename exp<U>::Neg>(e.v())) {
      const auto &[n, e_] = std::get<typename exp<U>::Neg>(e.v());
      return exp<V>::neg(
          EndoI2::endo(n),
          ft_exp<EndoI, EndoI0, EndoI1, EndoI2, EndoI3, U, V>(f, *e_));
    } else {
      const auto &[m] = std::get<typename exp<U>::EMeta>(e.v());
      return exp<V>::emeta(
          ft_meta<EndoI, EndoI0, EndoI1, EndoI2, EndoI3, U, V>(f, *m));
    }
  }

  template <typename EndoI, typename EndoI0, typename EndoI1, typename EndoI2,
            typename EndoI3, typename U, typename V, typename F0>
    requires Endo<EndoI, Flag> && Endo<EndoI0, Cmp> && Endo<EndoI1, Op> &&
             Endo<EndoI2, uint64_t> && Endo<EndoI3, Tag>
  static meta<V> ft_meta(F0 &&f, const meta<U> &m) {
    if (std::holds_alternative<typename meta<U>::MNull>(m.v())) {
      return meta<V>::mnull();
    } else {
      const auto &[e] = std::get<typename meta<U>::MExp>(m.v());
      return meta<V>::mexp(
          ft_exp<EndoI, EndoI0, EndoI1, EndoI2, EndoI3, U, V>(f, *e));
    }
  }

  template <typename EndoI, typename EndoI0, typename EndoI1, typename EndoI2,
            typename EndoI3>
    requires Endo<EndoI, Tag> && Endo<EndoI0, uint64_t> && Endo<EndoI1, Op> &&
             Endo<EndoI2, Cmp> && Endo<EndoI3, Flag>
  struct TFunctor_exp {
    template <typename CraneA0> using T = exp<CraneA0>;

    template <typename CraneA0, typename CraneA1>
    static exp<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> a0, exp<CraneA0> a1) {
      return ft_exp<EndoI3, EndoI2, EndoI1, EndoI0, EndoI, CraneA0, CraneA1>(
          std::move(a0), a1);
    }
  };

  struct Endo_tag {
    constexpr static Tag endo(Tag t) {
      switch (t) {
      case Tag::A: {
        return Tag::B;
      }
      case Tag::B: {
        return Tag::A;
      }
      default:
        std::unreachable();
      }
    }
  };

  static_assert(Endo<Endo_tag, Tag>);

  struct Endo_nat {
    constexpr static uint64_t endo(uint64_t x) { return x + 1; }
  };

  static_assert(Endo<Endo_nat, uint64_t>);

  struct Endo_op {
    constexpr static Op endo(Op x) { return x; }
  };

  static_assert(Endo<Endo_op, Op>);

  struct Endo_cmp {
    constexpr static Cmp endo(Cmp x) { return x; }
  };

  static_assert(Endo<Endo_cmp, Cmp>);

  struct Endo_flag {
    constexpr static Flag endo(Flag x) { return x; }
  };

  static_assert(Endo<Endo_flag, Flag>);
  static inline const exp<uint64_t> e0 = exp<uint64_t>::neg(
      UINT64_C(1), exp<uint64_t>::emeta(meta<uint64_t>::mexp(
                       exp<uint64_t>::lit(Tag::A, UINT64_C(2)))));
  static inline const exp<uint64_t> e1 =
      TFunctor_exp<Endo_tag, Endo_nat, Endo_op, Endo_cmp,
                   Endo_flag>::template tfmap<uint64_t, uint64_t>(
          [](uint64_t n) { return n + 10; },
          e0);
  static uint64_t sum_exp(const exp<uint64_t> &e);
  static inline const uint64_t result = sum_exp(e1);
};
