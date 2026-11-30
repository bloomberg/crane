#pragma once
/// @file
/// Crane bug: a module type declaring a record becomes a concept that its
/// implementations cannot satisfy.  The concept models each field
/// projection as a static function, requiring
/// `M::px(std::declval<typename M::pt>())`, but the implementing module
/// emits the record as a struct whose field `px` is a data member, with no
/// static projection: "no member named 'px' in 'Impl'".

#include <cstdint>

template <typename M>
concept T = requires {
  typename M::pt;
};

struct ModuleTypeRecordConcept {
  struct Impl {
    struct pt {
      uint64_t px;
    };
  };

  template <T X> struct Use {
    static uint64_t f(const typename X::pt &p) { return (p.px + 1); }
  };

  using U = Use<Impl>;
  static inline const uint64_t result = U::f(Impl::pt{UINT64_C(4)});
};
