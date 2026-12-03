#pragma once
/// @file

#include <cstdint>

struct ErasedRecord {
  struct ManyProps {
    uint64_t field0;
    uint64_t field1;
    uint64_t field2;
    uint64_t field3;
    uint64_t field4;
  };

  static uint64_t complex_match(const ManyProps &r);
  static uint64_t unusual_body(const ManyProps &r);

  struct MostlyProps {
    uint64_t real1;
    uint64_t real2;
    uint64_t real3;
  };

  static uint64_t access_mostly_props(const MostlyProps &r);
  static inline const uint64_t test1 = complex_match(ManyProps{1, 2, 3, 4, 5});
  static inline const uint64_t test2 = unusual_body(ManyProps{1, 2, 3, 4, 5});
  static inline const uint64_t test3 =
      access_mostly_props(MostlyProps{5, 10, 15});
};
