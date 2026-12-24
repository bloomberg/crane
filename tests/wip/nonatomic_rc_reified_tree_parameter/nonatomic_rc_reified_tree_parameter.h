#pragma once
/// @file
/// Crane bug: a function taking a reified tree, under `Set Crane NonAtomicRc`.
/// Its parameter is declared `crane::rc<ITree<uint64_t>>`, while trees are
/// built, and returned, as `std::shared_ptr<ITree<..>>`. Expected: compiles;
/// `t = 3`. Actual: "no viable conversion from 'std::shared_ptr\<ITree\<..\>\>'
/// to 'const crane::rc\<ITree\<..\>\>'". Found by Ephyra (FZ_RANK2), there as
/// "no matching function for call".

#define CRANE_NON_ATOMIC_RC 1
#include "rc.h"
#include <crane_itree.h>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>

struct NonatomicRcReifiedTreeParameter {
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

  template <typename R>
  static std::optional<R> runv(uint64_t fuel,
                               const std::shared_ptr<ITree<R>> &t0) {
    if (fuel == 0) {
      return std::optional<R>();
    }
    uint64_t f = fuel - 1;
    itreeF_t<R> _cs = t0->observe();
    if (std::holds_alternative<typename ITree<R>::Ret>(_cs)) {
      R r = std::get_if<typename ITree<R>::Ret>(&_cs)->value;
      return std::make_optional<R>(std::move(r));
    } else if (std::holds_alternative<typename ITree<R>::Tau>(_cs)) {
      std::shared_ptr<ITree<R>> t_ =
          std::get_if<typename ITree<R>::Tau>(&_cs)->next;
      return runv<R>(f, t_);
    } else {
      auto _x = crane_event_as<crane::obj>(
          std::get_if<typename ITree<R>::Vis>(&_cs)->effect);
      auto _x0 = std::get_if<typename ITree<R>::Vis>(&_cs)->cont;
      throw std::logic_error("absurd case");
    }
  }

  static uint64_t obv(const std::shared_ptr<ITree<uint64_t>> &t0);
  static std::shared_ptr<ITree<uint64_t>>
  idt(const crane::rc<ITree<uint64_t>> &t0);
  static inline const uint64_t t = obv(idt(itree_ret(UINT64_C(3))));
};
