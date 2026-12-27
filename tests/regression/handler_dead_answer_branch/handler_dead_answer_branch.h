#pragma once
/// @file
/// Crane bug: a match on an event `e : cntE T` has a branch per answer type,
/// and C++ compiles each at every `T` the function is used at. Only a branch
/// answering `unit` was guarded: `Rd : cntE nat` converted its `nat` to `T`
/// outright, so a handler used at `unit` did not compile ("no matching
/// conversion ... to std::monostate"). A function used at one answer only hid
/// it.

#include "crane_fn.h"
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

struct HandlerDeadAnswerBranch {
  enum class CntE { TICK, RD, ZERO };

  struct voidE {
    voidE() = delete;
  };

  /// The answer itself.
  template <typename T> static T answer(CntE e) {
    switch (e) {
    case CntE::TICK: {
      return []() -> T {
        if constexpr (crane_convertible<T, const std::monostate &>) {
          return crane_convert<T>(std::monostate{});
        } else {
          throw std::logic_error("unreachable: impossible dependent match "
                                 "branch");
        }
      }();
    }
    case CntE::RD: {
      return []() -> T {
        if constexpr (crane_convertible<T, const uint64_t &>) {
          return crane_convert<T>(UINT64_C(3));
        } else {
          throw std::logic_error("unreachable: impossible dependent match "
                                 "branch");
        }
      }();
    }
    case CntE::ZERO: {
      return []() -> T {
        if constexpr (crane_convertible<T, const bool &>) {
          return crane_convert<T>(false);
        } else {
          throw std::logic_error("unreachable: impossible dependent match "
                                 "branch");
        }
      }();
    }
    default:
      std::unreachable();
    }
  }

  static uint64_t use_answer();

  /// The answer inside a pair.
  template <typename T1>
  static Monads::stateT<uint64_t, crane_carrier_tc_1ad965ea5340ddbb, T1>
  count(CntE e) {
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
        case CntE::ZERO: {
          return std::make_pair(s, [&]() -> T1 {
            if constexpr (crane_convertible<T1, const bool &>) {
              return crane_convert<T1>(s == 0);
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

  static std::pair<uint64_t, uint64_t> use_count();
  /// No monad.
  static crane::obj pure(CntE e, uint64_t n);
  static uint64_t use_pure(uint64_t n);
};
