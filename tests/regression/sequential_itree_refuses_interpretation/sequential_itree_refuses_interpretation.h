#pragma once
/// @file
/// Under the sequential `Monad.ITree` an action is run where it is written, so
/// there is no tree to inspect or interpret. A program that needs one --
/// `interp`, `interp_state`, `mrec`, a match on `observe`, handlers joined by
/// `case_` -- is refused with a message saying so, where `interp` was refused
/// for a constructor view of `go` and `case_` gave C++ that did not compile
/// (found by Ephyra, FZ_RANK2). A handler by itself, an action passed around
/// unrun, and `case_` at plain functions are accepted.

#include "crane_fn.h"
#include <cstdint>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct Monads {
  template <typename S, template <typename> class M, typename A>
  using stateT = crane::fn<M<std::pair<S, A>>(S)>;
};

enum class CntE { TICK, RD };

struct VoidE {
  VoidE() = delete;
};

template <typename CraneTcArg>
using crane_carrier_tc_1ad965ea5340ddbb = crane::fn<CraneTcArg()>;

struct SequentialItreeRefusesInterpretation {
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

  static std::pair<uint64_t, uint64_t> direct();

  template <typename F>
  static std::pair<uint64_t, uint64_t> with_handler(F &&h) {
    return h(std::type_identity<uint64_t>{}, CntE::RD)(UINT64_C(3))();
  }

  static std::pair<uint64_t, uint64_t> passed();
  static uint64_t f(uint64_t n);
  static uint64_t g(bool b);
  static uint64_t functions();
};
