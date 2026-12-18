#pragma once
/// @file

#include "crane_fn.h"
#include <stdexcept>
#include <utility>

#include "Datatypes.h"

namespace CFG {
/// A record named, up to case, like the file that declares it. Under separate
/// extraction the file is a namespace, so the record is not merged into it:
/// `first_twice` calls `first` as the free function it is.
template <typename T> struct cfg {
  T init;
  typename Datatypes::template List<T> rest;

  // ACCESSORS
  template <typename U>
    requires crane_convertible<U, const T &>
  operator cfg<U>() const {
    return {[&]() -> U {
              if constexpr (crane_convertible<U, const T &>) {
                return crane_convert<U>(init);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            crane_convert<typename Datatypes::template List<U>>(rest)};
  }
};

template <typename T> T first(const cfg<T> &c) { return c.init; }

template <typename T> std::pair<T, T> first_twice(const cfg<T> &c) {
  return std::make_pair(first<T>(c), first<T>(c));
}
} // namespace CFG
