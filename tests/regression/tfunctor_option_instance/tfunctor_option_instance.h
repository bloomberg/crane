#pragma once
/// @file
/// Crane bug: the composed instance `TFunctor (fun T => option (F T))` builds
/// its `Some` at `std::any`.
///
/// Observed (bac0be39f): template \<typename T1, typename F1\>
/// std::optional\<T1\> TFunctor_option(std::type_identity_t\<TFunctor\<T1\>\>
/// h, F1 \&\&f, const std::optional\<T1\> \&ot) { if (ot.has_value()) { const
/// auto \&t0 = *ot; return std::make_optional\<std::any\>( std::any(tfmap\<T1,
/// std::any, std::any\>(h, f, std::any_cast\<T1\>(t0)))); ...
/// `Some (tfmap f t)` should be
/// `std::make_optional<T1>(tfmap<T1, ...>(h, f, t0))`. Diagnostics: error: no
/// viable conversion from returned value of type
/// 'optional\<decay_t\<std::any\>\>' to function return type
/// 'optional\<box\<std::any\>\>' error: no matching function for call to
/// 'tfmap' (at the use) The list version of the same composed instance
/// (`TFunctor_list'`, tfunctor_composed_instance) passes.
///
/// Reduced from Vellvm, `Syntax/Traversal.v:508` `TFunctor_option`: two of
/// Vellvm's twelve remaining errors on bac0be39f
/// (`Traversal::TFunctor_option<Exp<std::any>, ...>` and the `tfmap` call that
/// instantiates it).

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in nat can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`
struct Nat {
  // TYPES
  struct O {};

  struct S {
    std::shared_ptr<Nat> a0;
  };

  using variant_t = std::variant<O, S>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Nat() {}

  explicit Nat(O _v) : v_(_v) {}

  explicit Nat(S _v) : v_(std::move(_v)) {}

  static Nat o() { return Nat(O{}); }

  static Nat s(crane::shared_child_slot<Nat> a0) { return Nat(S{a0.take()}); }

  // MANIPULATORS
  ~Nat() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat> {
      if (auto *_alt = std::get_if<S>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Nat> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Nat(const Nat &) = default;
  Nat &operator=(const Nat &) = default;
  Nat(Nat &&) = default;
  Nat &operator=(Nat &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  bool eqb(const Nat &m) const {
    // Tail recursion as a loop.
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return true;
        } else {
          return false;
        }
      } else {
        const auto &[n_] = std::get<Nat::S>(_sv.v());
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return false;
        } else {
          const auto &[m_] = std::get<Nat::S>(cur_m->v());
          cur = n_.get();
          cur_m = m_.get();
        }
      }
    }
  }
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

struct TfunctorOptionInstance {
  template <TFunctor TFunctorI, typename U, typename V, typename F0>
  static typename TFunctorI::template T<V>
  tfmap(F0 &&f, typename TFunctorI::template T<U> x) {
    return TFunctorI::template tfmap<U, V>(f, std::move(x));
  }

  template <TFunctor TFunctorI> struct TFunctor_option {
    template <typename CraneA0>
    using T = std::optional<typename TFunctorI::template T<CraneA0>>;

    template <typename CraneA0, typename CraneA1>
    static std::optional<typename TFunctorI::template T<CraneA1>>
    tfmap(crane::fn<CraneA1(CraneA0)> f,
          std::optional<typename TFunctorI::template T<CraneA0>> ot) {
      if (ot.has_value()) {
        const typename TFunctorI::template T<CraneA0> &t = *ot;
        return std::make_optional<typename TFunctorI::template T<CraneA1>>(
            TFunctorI::template tfmap<CraneA0, CraneA1>(std::move(f), t));
      }
      return std::optional<typename TFunctorI::template T<CraneA1>>();
    }
  };

  template <typename T> struct box {
    T unbox;

    // ACCESSORS
    template <typename CraneU> operator box<CraneU>() const {
      return {[&]() -> CraneU {
        if constexpr (crane_convertible<CraneU, const T &>) {
          return crane_convert<CraneU>(unbox);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }
  };

  struct TFunctor_box {
    template <typename CraneA0> using T = box<CraneA0>;

    template <typename CraneA0, typename CraneA1>
    static box<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f, box<CraneA0> b) {
      return box<CraneA1>{f(std::move(b).unbox)};
    }
  };

  static_assert(TFunctor<TFunctor_box>);
  static inline const std::optional<box<Nat>> o =
      TFunctor_option<TFunctor_box>::template tfmap<Nat, Nat>(
          [](const Nat &x) { return Nat::s(x); },
          std::make_optional<box<Nat>>(box<Nat>{Nat::s(Nat::s(Nat::o()))}));
  static inline const bool is_three = []() -> bool {
    if (o.has_value()) {
      const box<Nat> &b = *o;
      return b.unbox.eqb(Nat::s(Nat::s(Nat::s(Nat::o()))));
    } else {
      return false;
    }
  }();
};
