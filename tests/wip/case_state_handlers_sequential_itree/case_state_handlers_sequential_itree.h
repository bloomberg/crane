#pragma once
/// @file
/// Crane bug: two handlers answering `stateT nat (itree voidE)` joined by
/// `case_`, under the sequential `Monad.ITree`, where an action is run as it is
/// evaluated and held suspended as a value. The carrier `itree voidE`, a type
/// argument of `stateT`, is the suspended action `crane::fn<_CraneTcArg()>`,
/// abstracted over its answer. Expected: compiles; `t` performs to `(3, 3)`.
/// Actual: `hs` suspends `itree_case(..)(x, x0)` as if it gave the performed
/// pair, but a handler declared at `stateT` answers the suspended action: "no
/// viable conversion" to `Monads::stateT<..>`. Found by Ephyra (FZ_RANK2).

#include <crane_itree.h>
#include <cstdint>
#include <stdexcept>
#include <utility>
#include <variant>

struct Monads {
  template <typename S, template <typename> class M, typename A>
  using stateT = crane::fn<M<std::pair<S, A>>(S)>;
};

template <typename CraneTcArg>
using crane_carrier_tc_1ad965ea5340ddbb = crane::fn<CraneTcArg()>;

struct CaseStateHandlersSequentialItree {
  enum class CntE { TICK, RD };

  struct logE {
    // DATA
    uint64_t a0;

    // ACCESSORS
    logE clone() const { return {a0}; }

    // CREATORS
    static logE log(uint64_t a0) { return {a0}; }
  };

  struct voidE {
    voidE() = delete;
  };

  template <typename T1>
  static Monads::stateT<uint64_t, crane_carrier_tc_1ad965ea5340ddbb, T1>
  hc(CntE e) {
    return [=](uint64_t s) {
      return [=]() -> std::pair<uint64_t, T1> {
        switch (e) {
        case CntE::TICK: {
          return std::make_pair(s + 1, []() -> T1 {
            if constexpr (crane_convertible<T1, const std::monostate &>) {
              return crane_convert<T1>(std::monostate{});
            } else {
              throw std::logic_error("unreachable: impossible dependent match "
                                     "branch");
            }
          }());
        }
        case CntE::RD: {
          return std::make_pair(s, [&]() -> T1 {
            if constexpr (crane_convertible<T1, const uint64_t &>) {
              return crane_convert<T1>(s);
            } else {
              throw std::logic_error("unreachable: impossible dependent match "
                                     "branch");
            }
          }());
        }
        default:
          std::unreachable();
        }
      };
    };
  }

  template <typename T1>
  static Monads::stateT<uint64_t, crane_carrier_tc_1ad965ea5340ddbb, T1>
  hl(logE e) {
    return [=, e = std::move(e)](uint64_t s) {
      return [=, e = e]() {
        const auto &[n] = e;
        return std::make_pair(s * 3 + n, []() -> T1 {
          if constexpr (crane_convertible<T1, const std::monostate &>) {
            return crane_convert<T1>(std::monostate{});
          } else {
            throw std::logic_error("unreachable: impossible dependent match "
                                   "branch");
          }
        }());
      };
    };
  }

  template <typename T1>
  static Monads::stateT<uint64_t, crane_carrier_tc_1ad965ea5340ddbb, T1>
  hs(Sum1<CntE, logE, T1> x) {
    return [=, x = std::move(x)](uint64_t x0) {
      return [=, x = x]() {
        return itree_case(
            [](const CntE &a0)
                -> Monads::stateT<uint64_t, crane_carrier_tc_1ad965ea5340ddbb, crane::obj> {
              return hc<crane::obj>(crane_convert<CntE>(a0));
            },
            [](const logE &a0)
                -> Monads::stateT<uint64_t, crane_carrier_tc_1ad965ea5340ddbb, crane::obj> {
              return hl<crane::obj>(crane_convert<logE>(a0));
            })(x, x0);
      };
    };
  }

  static std::pair<uint64_t, uint64_t> t();
};
