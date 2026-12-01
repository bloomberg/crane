#pragma once
/// @file
/// A function generic in an <tt>ST\.Refs</tt> `R` before the record it takes is
/// generated as a method of the record; a call to it from another such
/// method took the wrong argument as its receiver: `slot t k` called
/// `slot` on `k`, passing the record.  The receiver's position among the
/// C++ arguments counted the dropped `R`; it now skips every binder a
/// declaration drops.  Expected: 7.

#include "fn.h"
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct MethodReceiverAfterRefs {
  template <typename K> struct Tab {
    crane::fn<uint64_t(K)> key_of;
    std::shared_ptr<uint64_t> cell;

    /// The number of @p k.
    uint64_t slot(const K &k) const { return this->key_of(k); }

    /// Add the number of @p k to the counter.
    void bump(const K &k) const {
      uint64_t v = *this->cell.get();
      auto _once1 = this->cell;
      auto _once2 = v + this->slot(k);
      *_once1.get() = _once2;
    }

    /// The counter.
    uint64_t count() const { return *this->cell.get(); }

    /// A table numbering keys by @p f, its counter at `0`.
    template <typename T1, typename F0> static Tab<T1> make(F0 &&f) {
      std::shared_ptr<uint64_t> c = std::make_shared<uint64_t>(UINT64_C(0));
      return Tab<T1>{f, std::move(c)};
    }
  };
};
