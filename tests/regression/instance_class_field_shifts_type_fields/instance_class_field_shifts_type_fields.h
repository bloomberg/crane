#pragma once
/// @file
/// Crane bug, found extracting qedb (`QCert/ForeignRuntime.v`'s
/// `qedb_foreign_operators`, whose class is Q*cert's `foreign_operators`): an
/// instance of a class whose fields are a type, an `EqDec` of it, a `ToStr` of
/// it (a class-typed field) and a second type was emitted with the fields
/// misassigned: `using unary = bool; using unary_tostr = uint64_t;` and no
/// `binary`. With `binary_dec`/`binary_tostr` fields as well (`Ops2`) the
/// struct named an undeclared `T3`; with the `EqDec` field left out (`Ops3`)
/// extraction stopped with the anomaly "the recorded nested structs ... no
/// longer agree with the plan".
///
/// Three causes. The class-typed field is promoted to an associated type and so
/// takes a slot among the class's type variables, but the constructor's type
/// arguments were read off the erased type fields only, so every later type
/// field landed on its predecessor's name; each promoted field now gives one
/// argument, an instance field an erased one, which no `using` is written for.
/// `Ops3`'s fields all counted as types, so nothing was promoted and the
/// instance's struct came out empty; a field holding an instance now counts as
/// data. And the inline record <tt>{| toStr := \.\.\. |}</tt> had no struct for
/// `ops::unary_tostr` to name: the `instance_fields` core pass declares it as
/// an instance of its own (`ops_unary_tostr`) ahead of the instance. Expected:
/// `m = 1 + 10 + 3 = 14`, `m2 = 1 + 10 + 3 + 100`, `m3 = 1 + 3`.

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
/// The original's shape: `InstanceClassFieldShiftsTypeFields::binary` has its
/// own `EqDec` and `InstanceClassFieldShiftsTypeFields::ToStr`.
template <typename I>
concept Ops2 = requires {
  typename I::unary2;
  typename I::unary2_tostr;
  typename I::binary2;
  typename I::binary2_tostr;
  { I::unary2_dec() } -> std::convertible_to<EqDec<typename I::unary2>>;
  { I::binary2_dec() } -> std::convertible_to<EqDec<typename I::binary2>>;
};
/// No `EqDec` field: only `InstanceClassFieldShiftsTypeFields::ToStr` sits
/// between the type fields.
template <typename I>
concept Ops3 = requires {
  typename I::unary3;
  typename I::unary3_tostr;
  typename I::binary3;
};

struct InstanceClassFieldShiftsTypeFields {
  using unary = crane::obj;
  using binary = crane::obj;
  static uint64_t bool_tostr(bool b);
  static bool bool_dec(bool x, bool y);

  struct ops_unary_tostr {
    static constexpr uint64_t toStr(bool b) { return bool_tostr(b); }
  };

  static_assert(ToStr<ops_unary_tostr, bool>);

  struct ops {
    using unary_tostr = ops_unary_tostr;
    using unary = bool;
    using binary = uint64_t;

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
      requires crane_convertible<unary, const U0 &> &&
               crane_convertible<binary, const U1 &>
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

    uint64_t f() const {
      if (std::holds_alternative<typename e<unary, binary>::EU>(this->v())) {
        const auto &[u] = std::get<typename e<unary, binary>::EU>(this->v());
        return ops::unary_tostr::toStr(u) +
               (EquivDec::template equiv_dec<bool>(ops::unary_dec(), u,
                                                   u) ? UINT64_C(10)
                                                      : UINT64_C(0));
      } else {
        const auto &[b] = std::get<typename e<unary, binary>::EB>(this->v());
        return b;
      }
    }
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

  static inline const uint64_t m =
      e<ops::unary, ops::binary>::eu(true).f() +
      e<ops::unary, ops::binary>::eb(UINT64_C(3)).f();
  using unary2 = crane::obj;
  using binary2 = crane::obj;
  static uint64_t nat_tostr(uint64_t n);
  static bool nat_dec(uint64_t n, uint64_t x0);

  struct ops2_unary2_tostr {
    static constexpr uint64_t toStr(bool b) { return bool_tostr(b); }
  };

  static_assert(ToStr<ops2_unary2_tostr, bool>);

  struct ops2_binary2_tostr {
    static constexpr uint64_t toStr(uint64_t n) { return nat_tostr(n); }
  };

  static_assert(ToStr<ops2_binary2_tostr, uint64_t>);

  struct ops2 {
    using unary2_tostr = ops2_unary2_tostr;
    using binary2_tostr = ops2_binary2_tostr;
    using unary2 = bool;
    using binary2 = uint64_t;

    static constexpr EqDec<bool> unary2_dec() { return bool_dec; }

    static constexpr EqDec<uint64_t> binary2_dec() { return nat_dec; }
  };

  static_assert(Ops2<ops2>);

  template <typename unary2, typename binary2> struct e2 {
    // TYPES
    struct EU2 {
      unary2 a0;
    };

    struct EB2 {
      binary2 a0;
    };

    using variant_t = std::variant<EU2, EB2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    e2() {}

    explicit e2(EU2 _v) : v_(std::move(_v)) {}

    explicit e2(EB2 _v) : v_(std::move(_v)) {}

    template <typename U0, typename U1>
      requires crane_convertible<unary2, const U0 &> &&
               crane_convertible<binary2, const U1 &>
    e2(const e2<U0, U1> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename e2<U0, U1>::EU2>(_other.v())) {
              const auto &[a0] = std::get<typename e2<U0, U1>::EU2>(_other.v());
              return EU2{[&]() -> unary2 {
                if constexpr (crane_convertible<unary2, const U0 &>) {
                  return crane_convert<unary2>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else {
              const auto &[a0] = std::get<typename e2<U0, U1>::EB2>(_other.v());
              return EB2{[&]() -> binary2 {
                if constexpr (crane_convertible<binary2, const U1 &>) {
                  return crane_convert<binary2>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            }
          }()) {}

    static e2<unary2, binary2> eu2(unary2 a0) {
      return e2<unary2, binary2>(EU2{std::move(a0)});
    }

    static e2<unary2, binary2> eb2(binary2 a0) {
      return e2<unary2, binary2>(EB2{std::move(a0)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t f2() const {
      if (std::holds_alternative<typename e2<unary2, binary2>::EU2>(this->v())) {
        const auto &[u] =
            std::get<typename e2<unary2, binary2>::EU2>(this->v());
        return ops2::unary2_tostr::toStr(u) +
               (EquivDec::template equiv_dec<bool>(ops2::unary2_dec(), u,
                                                   u) ? UINT64_C(10)
                                                      : UINT64_C(0));
      } else {
        const auto &[b] =
            std::get<typename e2<unary2, binary2>::EB2>(this->v());
        return ops2::binary2_tostr::toStr(b) +
               (EquivDec::template equiv_dec<uint64_t>(ops2::binary2_dec(), b,
                                                       b) ? UINT64_C(100)
                                                          : UINT64_C(0));
      }
    }
  };

  template <Ops2 Ops2I, typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const typename Ops2I::unary2 &> &&
             std::is_invocable_r_v<P, G &, const typename Ops2I::binary2 &>
  static P
  e2_rect(F &&eU2, G &&eB2,
          const e2<typename Ops2I::unary2, typename Ops2I::binary2> &e0) {
    if (std::holds_alternative<
            typename e2<typename Ops2I::unary2, typename Ops2I::binary2>::EU2>(
            e0.v())) {
      const auto &[u] = std::get<
          typename e2<typename Ops2I::unary2, typename Ops2I::binary2>::EU2>(
          e0.v());
      return eU2(u);
    } else {
      const auto &[b] = std::get<
          typename e2<typename Ops2I::unary2, typename Ops2I::binary2>::EB2>(
          e0.v());
      return eB2(b);
    }
  }

  template <Ops2 Ops2I, typename P, typename F, typename G>
  static P
  e2_rec(F &&eU2, G &&eB2,
         const e2<typename Ops2I::unary2, typename Ops2I::binary2> &e0) {
    return e2_rect<Ops2I, P>(eU2, eB2, e0);
  }

  static inline const uint64_t m2 =
      e2<ops2::unary2, ops2::binary2>::eu2(true).f2() +
      e2<ops2::unary2, ops2::binary2>::eb2(UINT64_C(3)).f2();
  using unary3 = crane::obj;
  using binary3 = crane::obj;

  struct ops3_unary3_tostr {
    static constexpr uint64_t toStr(bool b) { return bool_tostr(b); }
  };

  static_assert(ToStr<ops3_unary3_tostr, bool>);

  struct ops3 {
    using unary3_tostr = ops3_unary3_tostr;
    using unary3 = bool;
    using binary3 = uint64_t;
  };

  static_assert(Ops3<ops3>);

  template <typename unary3, typename binary3> struct e3 {
    // TYPES
    struct EU3 {
      unary3 a0;
    };

    struct EB3 {
      binary3 a0;
    };

    using variant_t = std::variant<EU3, EB3>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    e3() {}

    explicit e3(EU3 _v) : v_(std::move(_v)) {}

    explicit e3(EB3 _v) : v_(std::move(_v)) {}

    template <typename U0, typename U1>
      requires crane_convertible<unary3, const U0 &> &&
               crane_convertible<binary3, const U1 &>
    e3(const e3<U0, U1> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename e3<U0, U1>::EU3>(_other.v())) {
              const auto &[a0] = std::get<typename e3<U0, U1>::EU3>(_other.v());
              return EU3{[&]() -> unary3 {
                if constexpr (crane_convertible<unary3, const U0 &>) {
                  return crane_convert<unary3>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else {
              const auto &[a0] = std::get<typename e3<U0, U1>::EB3>(_other.v());
              return EB3{[&]() -> binary3 {
                if constexpr (crane_convertible<binary3, const U1 &>) {
                  return crane_convert<binary3>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            }
          }()) {}

    static e3<unary3, binary3> eu3(unary3 a0) {
      return e3<unary3, binary3>(EU3{std::move(a0)});
    }

    static e3<unary3, binary3> eb3(binary3 a0) {
      return e3<unary3, binary3>(EB3{std::move(a0)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t f3() const {
      if (std::holds_alternative<typename e3<unary3, binary3>::EU3>(this->v())) {
        const auto &[u] =
            std::get<typename e3<unary3, binary3>::EU3>(this->v());
        return ops3::unary3_tostr::toStr(u);
      } else {
        const auto &[b] =
            std::get<typename e3<unary3, binary3>::EB3>(this->v());
        return b;
      }
    }
  };

  template <Ops3 Ops3I, typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const typename Ops3I::unary3 &> &&
             std::is_invocable_r_v<P, G &, const typename Ops3I::binary3 &>
  static P
  e3_rect(F &&eU3, G &&eB3,
          const e3<typename Ops3I::unary3, typename Ops3I::binary3> &e0) {
    if (std::holds_alternative<
            typename e3<typename Ops3I::unary3, typename Ops3I::binary3>::EU3>(
            e0.v())) {
      const auto &[u] = std::get<
          typename e3<typename Ops3I::unary3, typename Ops3I::binary3>::EU3>(
          e0.v());
      return eU3(u);
    } else {
      const auto &[b] = std::get<
          typename e3<typename Ops3I::unary3, typename Ops3I::binary3>::EB3>(
          e0.v());
      return eB3(b);
    }
  }

  template <Ops3 Ops3I, typename P, typename F, typename G>
  static P
  e3_rec(F &&eU3, G &&eB3,
         const e3<typename Ops3I::unary3, typename Ops3I::binary3> &e0) {
    return e3_rect<Ops3I, P>(eU3, eB3, e0);
  }

  static inline const uint64_t m3 =
      e3<ops3::unary3, ops3::binary3>::eu3(true).f3() +
      e3<ops3::unary3, ops3::binary3>::eb3(UINT64_C(3)).f3();
};

template <typename A>
bool EquivDec::equiv_dec(const std::type_identity_t<EqDec<A>> &eqDec,
                         const A &x, const A &x0) {
  return eqDec(x, x0);
}
