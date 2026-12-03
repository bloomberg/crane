#pragma once
/// @file
/// Crane bug, found extracting qedb (`QCert/ForeignRuntime.v`'s
/// `qedb_foreign_operators`, whose class is Q*cert's `foreign_operators`): an
/// instance of a class whose fields are a type, an `EqDec` of it, a `ToStr` of
/// it (a definitional class field) and a second type is emitted with the fields
/// misassigned:
///
/// `using unary = bool; using unary_tostr = uint64_t;` and no `binary`, so
/// `static_assert(Ops<ops>)` fails and every `ops::binary` is
/// `no member named 'binary'`. The `ToStr` field is written as a type alias,
/// holding what looks like the next type field's value, and the type field
/// after it is lost. With the `binary_dec`/`binary_tostr` fields of the
/// original the struct also comes out with `static EqDec<T3> binary_dec()`,
/// naming an undeclared `T3`; with the `EqDec` field left out (only `unary`,
/// `unary_tostr`, `binary`) extraction stops with the anomaly "the recorded
/// nested structs: planned but not printed ops ... no longer agree with the
/// plan". Independent of where the instance is written: the same in a `Module`
/// and in a file module. Expected: `m = 1 + 10 + 3 = 14`.

#include "crane_fn.h"
#include <concepts>
#include <cstdint>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

/// The `EqDec` class gives a decision procedure for a particular setoid
/// equality.
template <typename A> using EqDec = crane::fn<bool(A, A)>;

struct EquivDec {
  template <typename A>
  static bool equiv_dec(const std::type_identity_t<EqDec<A>> &eqDec, const A &x,
                        const A &x0);
};

template <typename I, typename A>
concept ToStr = requires {
  { I::toStr(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};
template <typename I>
concept Ops = requires {
  typename I::unary;
  typename I::unary_tostr;
  typename I::binary;
  { I::unary_dec() } -> std::convertible_to<EqDec<typename I::unary>>;
};

struct InstanceClassFieldShiftsTypeFields {
  using unary = crane::obj;
  using binary = crane::obj;
  static uint64_t bool_tostr(bool b);
  static bool bool_dec(bool x, bool y);

  struct ops {
    using unary = bool;
    using unary_tostr = uint64_t;

    static constexpr EqDec<bool> unary_dec() { return bool_dec; }
  };

  static_assert(Ops<ops>);

  template <typename unary, typename binary> struct e {
    // TYPES
    struct EU {
      unary a0;
    };

    struct EB {
      binary a0;
    };

    using variant_t = std::variant<EU, EB>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    e() {}

    explicit e(EU _v) : v_(std::move(_v)) {}

    explicit e(EB _v) : v_(std::move(_v)) {}

    template <typename U0, typename U1>
    e(const e<U0, U1> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename e<U0, U1>::EU>(_other.v())) {
              const auto &[a0] = std::get<typename e<U0, U1>::EU>(_other.v());
              return EU{[&]() -> unary {
                if constexpr (crane_convertible<unary, const U0 &>) {
                  return crane_convert<unary>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else {
              const auto &[a0] = std::get<typename e<U0, U1>::EB>(_other.v());
              return EB{[&]() -> binary {
                if constexpr (crane_convertible<binary, const U1 &>) {
                  return crane_convert<binary>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            }
          }()) {}

    static e<unary, binary> eu(unary a0) {
      return e<unary, binary>(EU{std::move(a0)});
    }

    static e<unary, binary> eb(binary a0) {
      return e<unary, binary>(EB{std::move(a0)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <Ops OpsI, typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const typename OpsI::unary &> &&
             std::is_invocable_r_v<P, G &, const typename OpsI::binary &>
  static P e_rect(F &&eU, G &&eB,
                  const e<typename OpsI::unary, typename OpsI::binary> &e0) {
    if (std::holds_alternative<
            typename e<typename OpsI::unary, typename OpsI::binary>::EU>(e0.v())) {
      const auto &[u] =
          std::get<typename e<typename OpsI::unary, typename OpsI::binary>::EU>(
              e0.v());
      return eU(u);
    } else {
      const auto &[b] =
          std::get<typename e<typename OpsI::unary, typename OpsI::binary>::EB>(
              e0.v());
      return eB(b);
    }
  }

  template <Ops OpsI, typename P, typename F, typename G>
  static P e_rec(F &&eU, G &&eB,
                 const e<typename OpsI::unary, typename OpsI::binary> &e0) {
    return e_rect<OpsI, P>(eU, eB, e0);
  }

  static uint64_t f(const e<ops::unary, ops::binary> &x);
  static inline const uint64_t m =
      f(e<ops::unary, ops::binary>::eu(true)) +
      f(e<ops::unary, ops::binary>::eb(UINT64_C(3)));
};

template <typename A>
bool EquivDec::equiv_dec(const std::type_identity_t<EqDec<A>> &eqDec,
                         const A &x, const A &x0) {
  return eqDec(x, x0);
}
