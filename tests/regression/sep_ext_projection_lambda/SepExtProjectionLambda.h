#pragma once
/// @file

#include <cstdint>
#include <memory>
#include <optional>
#include <variant>

#include "Datatypes.h"
#include "ListDef.h"

namespace SepExtProjectionLambda {
template <typename M>
concept Sig = requires {
  typename M::A;
};

template <Sig S> struct Worker {
  struct item {
    uint64_t label;
    typename S::A payload;
  };

  static uint64_t get_label(const item &x) { return x.label; }

  static typename Datatypes::template List<uint64_t>
  all_labels(const typename Datatypes::template List<item> &xs) {
    return ListDef::template map<item, uint64_t>(
        [](const item &i) { return i.label; },
        xs);
  }

  static std::optional<typename S::A>
  find_label(uint64_t target,
             const typename Datatypes::template List<item> &xs) {
    if (std::holds_alternative<typename Datatypes::template List<item>::Nil>(
            xs.v())) {
      return std::optional<typename S::A>();
    } else {
      const auto &[x, rest] =
          std::get<typename Datatypes::template List<item>::Cons>(xs.v());
      return x.label == target ? std::make_optional<typename S::A>(x.payload)
                               : find_label(target, *rest);
    }
  }
};
} // namespace SepExtProjectionLambda
