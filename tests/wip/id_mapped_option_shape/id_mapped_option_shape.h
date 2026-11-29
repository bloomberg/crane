#pragma once

#include <cstdint>
#include <memory>
#include <optional>

struct Datatypes {
  template <typename T1> static T1 id(T1 x);
};

struct IdMappedOptionShape {
  static uint64_t fo(std::optional<uint64_t> o);
  static inline const uint64_t m =
      fo(Datatypes::template id<std::optional<uint64_t>>(
          std::make_optional<uint64_t>(UINT64_C(4))));
};

template <typename T1> T1 Datatypes::id(T1 x) { return x; }
