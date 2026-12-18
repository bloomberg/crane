#pragma once
/// @file
/// Crane bug: a constructor whose continuation field's domain is computed from
/// another field (`Mchoose (c : MemC) (k : memCType c -> MemS A)`, `memCType` a
/// type-level function, erased to `std::any`) is built from a generic function
/// taking the continuation at the *concrete* domain.
///
/// Observed (post-pattern_binder_state_boxed install): template \<typename T1,
/// typename F0\> static MemS\<T1\> Mfresh_prov(F0 \&\&k) { return
/// MemS\<T1\>::mchoose(MemC::CFRESH_PROV, k); // k : bool -\> MemS\<T1\> }
/// static MemS\<T1\> mchoose(MemC c, std::function\<MemS\<T1\>(memCType)\> k);
/// // memCType = std::any Diagnostic: error: no viable conversion from '(lambda
/// ...)' to 'std::function\<MemS\<bool\> (memCType)\>' (aka
/// 'std::function\<MemS\<bool\> (std::any)\>') The continuation needs adapting
/// at the erased domain (take `std::any`, `any_cast` to the concrete type the
/// choice fixes) when it is stored.
///
/// Reduced from Vellvm's memory model (`MemS` / `Mchoose` / `memCType` in
/// `Semantics/Interfaces/Memory.v`; `Memory0::Mfresh_prov` and
/// `Memory0::Mnext_key`): 2 of Vellvm's 8 remaining errors, plus the crane_fn.h
/// functional cast.

#include "crane_fn.h"
#include <stdexcept>
#include <utility>
#include <variant>

struct DependentChoiceContinuation {
  enum class MemC { CNEXT_KEY, CFRESH_PROV };

  template <typename P>
  static P MemC_rect(P cnext_key0, P cfresh_prov0, MemC m) {
    switch (m) {
    case MemC::CNEXT_KEY: {
      return cnext_key0;
    }
    case MemC::CFRESH_PROV: {
      return cfresh_prov0;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P MemC_rec(P cnext_key0, P cfresh_prov0, MemC m) {
    return MemC_rect<P>(std::move(cnext_key0), std::move(cfresh_prov0), m);
  }

  using memCType = crane::obj;

  template <typename A> struct MemS {
    // TYPES
    struct MRet {
      A a;
    };

    struct Mchoose {
      MemC c;
      crane::fn<MemS<A>(memCType)> k;
    };

    using variant_t = std::variant<MRet, Mchoose>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    MemS() {}

    explicit MemS(MRet _v) : v_(std::move(_v)) {}

    explicit MemS(Mchoose _v) : v_(std::move(_v)) {}

    template <typename U>
      requires crane_convertible<A, const U &>
    MemS(const MemS<U> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename MemS<U>::MRet>(_other.v())) {
              const auto &[a] = std::get<typename MemS<U>::MRet>(_other.v());
              return MRet{[&]() -> A {
                if constexpr (crane_convertible<A, const U &>) {
                  return crane_convert<A>(a);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else {
              const auto &[c, k] =
                  std::get<typename MemS<U>::Mchoose>(_other.v());
              return Mchoose{c, crane_convert<crane::fn<MemS<A>(memCType)>>(k)};
            }
          }()) {}

    static MemS<A> mret(A a) { return MemS<A>(MRet{std::move(a)}); }

    static MemS<A> mchoose(MemC c, crane::fn<MemS<A>(memCType)> k) {
      return MemS<A>(Mchoose{c, std::move(k)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P>
  static P MemS_rect(const std::type_identity_t<crane::fn<P(A)>> &mRet,
                     const std::type_identity_t<
                         crane::fn<P(MemC, crane::fn<MemS<A>(memCType)>,
                                     crane::fn<P(memCType)>)>> &mchoose,
                     const MemS<A> &m) {
    if (std::holds_alternative<typename MemS<A>::MRet>(m.v())) {
      const auto &[a] = std::get<typename MemS<A>::MRet>(m.v());
      return mRet(a);
    } else {
      const auto &[c, k] = std::get<typename MemS<A>::Mchoose>(m.v());
      return mchoose(
          c, k, [=, k = k, mRet = mRet, mchoose = mchoose](memCType x) {
            return MemS_rect<A, P>(mRet, crane_erase_fn<P>(mchoose),
                                   crane_call_erased(k, std::move(x)));
          });
    }
  }

  template <typename A, typename P, typename F, typename G>
  static P MemS_rec(F &&mRet, G &&mchoose, const MemS<A> &m) {
    return MemS_rect<A, P>(mRet, crane_erase_fn<P>(mchoose), m);
  }

  template <typename A, typename F> static MemS<A> Mfresh_prov(F &&k) {
    return MemS<A>::mchoose(MemC::CFRESH_PROV, crane_erase_fn<MemS<A>>(k));
  }

  static inline const MemS<bool> fresh_prov =
      Mfresh_prov<bool>([](bool p) { return MemS<bool>::mret(p); });
  static bool run(const MemS<bool> &m);
  static inline const bool is_true = run(fresh_prov);
};
