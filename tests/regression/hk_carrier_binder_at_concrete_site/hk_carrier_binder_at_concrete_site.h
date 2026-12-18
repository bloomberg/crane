#pragma once
/// @file
/// A holder struct is emitted with its *binder* rather than the concrete
/// carrier, at a use site that has no binder in scope.
///
/// Crane 486862356 mints \`_crane_carrier_tchN\` for a carrier of arity above
/// one and writes \`NAME\<T1\>::template c\`. Inside the traversal instances
/// that is right -- \`TFunctor_mcfg\` is a template and \`T1\` is its
/// parameter, and those three sites now compile. But Vellvm also instantiates
/// the same traversal from a *non-generic* definition:
///
/// Class ConvertTyp (F: Set -\> Set) := convert_typ : list (ident*typ) -\> F
/// typ -\> F dtyp. Instance ConvertTyp_mcfg : ConvertTyp mcfg := fun env =\>
/// tfmap (typ_to_dtyp env).
///
/// with \`mcfg = fun T =\> modul T (cfg T)\`.  That emits.
///
/// static inline const ConvertTyp\<mcfg\> ConvertTyp_mcfg = []() { ... return
/// Traversal::template tfmap\<_crane_carrier_tch1\<T1\>::template c\>([]() {
///
/// and there is no \`T1\` here -- this is a \`static inline const\`
/// initialiser, not a template. The concrete carrier is known (\`cfg\`), and
/// the working sites in the same header show the spelling that wants emitting:
/// \`_crane_carrier_tch1\<cfg\>::template c\`.
///
/// Two diagnostics, one defect. The second is knock-on: with \`T1\` undeclared
/// clang cannot see \`_crane_carrier_tch1\<T1\>\` as a template, so it also
/// rejects the \`template\` keyword.
///
/// error: use of undeclared identifier 'T1' error: 'template' keyword not
/// permitted here.
///
/// Expected: \`convert_holder\` names \`cfg\`, or whatever the concrete
/// argument is.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

/// `nat` is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in `nat` can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`.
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

  bool ltb(const Nat &m) const {
    return Nat::s(crane::shared_child(this)).leb(m);
  }

  bool leb(const Nat &m) const {
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (const auto *s = std::get_if<S>(&cur->v())) {
      const auto &[n_] = *s;
      if (std::holds_alternative<O>(cur_m->v())) {
        return false;
      }
      const auto &[m_] = std::get<S>(cur_m->v());
      cur = n_.get();
      cur_m = m_.get();
    }
    return true;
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

template <TFunctor TFunctorI, typename U, typename V, typename F>
typename TFunctorI::template T<V> tfmap(F &&f,
                                        typename TFunctorI::template T<U> x) {
  return TFunctorI::template tfmap<U, V>(f, std::move(x));
}

template <typename T> struct box {
  T b_payload;

  // ACCESSORS
  template <typename U>
    requires crane_convertible<U, const T &>
  operator box<U>() const {
    return {[&]() -> U {
      if constexpr (crane_convertible<U, const T &>) {
        return crane_convert<U>(b_payload);
      } else {
        throw std::logic_error("unreachable: inactive constructor field at "
                               "this instantiation");
      }
    }()};
  }
};

struct TFunctor_box {
  template <typename A0> using T = box<A0>;

  template <typename A0, typename A1>
  static box<A1> tfmap(crane::fn<A1(A0)> f, box<A0> b) {
    return box<A1>{f(std::move(b).b_payload)};
  }
};

static_assert(TFunctor<TFunctor_box>);

template <typename T, typename Body> struct holder {
  T h_head;
  Body h_body;

  // ACCESSORS
  template <typename U0, typename U1>
    requires crane_convertible<U0, const T &> &&
             crane_convertible<U1, const Body &>
  operator holder<U0, U1>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const T &>) {
                return crane_convert<U0>(h_head);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const Body &>) {
                return crane_convert<U1>(h_body);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }
};

template <TFunctor TFunctorI> struct TFunctor_holder {
  template <typename A0>
  using T = holder<A0, typename TFunctorI::template T<A0>>;

  template <typename A0, typename A1>
  static holder<A1, typename TFunctorI::template T<A1>>
  tfmap(crane::fn<A1(A0)> f, holder<A0, typename TFunctorI::template T<A0>> m) {
    return holder<A1, typename TFunctorI::template T<A1>>{
        f(m.h_head), TFunctorI::template tfmap<A0, A1>(f, m.h_body)};
  }
};

template <typename I>
concept Convert = requires {
  typename I::template F<crane::obj>;
  {
    I::convert(std::declval<Nat>(), std::declval<typename I::template F<Nat>>())
  } -> std::convertible_to<typename I::template F<bool>>;
};

template <Convert ConvertI>
typename ConvertI::template F<bool>
convert(const Nat &x, typename ConvertI::template F<Nat> x0) {
  return ConvertI::convert(x, std::move(x0));
}

struct Convert_holder {
  template <typename A0> using F = holder<A0, box<A0>>;

  static holder<bool, box<bool>> convert(Nat n, holder<Nat, box<Nat>> a0) {
    return TFunctor_holder<TFunctor_box>::template tfmap<Nat, bool>(
        [=, n = std::move(n)](const Nat &x) { return n.ltb(x); },
        std::move(a0));
  }
};

static_assert(Convert<Convert_holder>);
holder<bool, box<bool>> run(const holder<Nat, box<Nat>> &m);
