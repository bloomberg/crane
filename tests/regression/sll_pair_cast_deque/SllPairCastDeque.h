#pragma once
/// @file
/// WIP test: spurious any_cast on concrete pair/deque fields.
/// Same as sll_pair_cast but with DequeList mapping enabled.
/// Crane generates any_cast\<std::deque\<std::any\>\>(l) where l is already
/// a concrete std::deque\<sll_frame\>. Causes bad_any_cast at runtime.
///
/// Reproduces parse-a-lot's SLLPrediction::sll_final_config crash
/// when using Mapping.DequeList.

#include "obj.h"
#include <cstdint>
#include <deque>
#include <memory>
#include <optional>
#include <utility>

namespace SllPairCastDeque {
struct SllPairCastDeque {
  /// A frame record with a concrete structure
  struct sll_frame {
    std::optional<uint64_t> fr_ret;
    std::deque<uint64_t> fr_suf;
  };

  /// A stack: pair of frame and list of frames
  using sll_stack = std::pair<sll_frame, std::deque<sll_frame>>;

  /// A subparser record with a stack field
  struct sll_subparser {
    std::deque<uint64_t> sll_pred;
    sll_stack sll_stk;
  };

  /// Deep pattern match on the record that destructures the pair inside.
  /// With DequeList, Crane generates:
  /// any_cast\<pair\<sll_frame, deque\<sll_frame\>\>\>(sll_stk0)
  /// where sll_stk0 is already the concrete pair type.
  /// Also generates:
  /// any_cast\<deque\<any\>\>(l)
  /// where l is already deque\<sll_frame\>.
  static bool sll_final_config(const sll_subparser &sp);

  /// Test values
  static const bool &test_final() {
    static const bool v = sll_final_config(sll_subparser{
        [](auto _a0, auto _a1) {
          _a1.push_front(_a0);
          return _a1;
        }(UINT64_C(1), [](auto _a0, auto _a1) {
          _a1.push_front(_a0);
          return _a1;
        }(UINT64_C(2), std::deque<uint64_t>{})),
        std::make_pair(
            sll_frame{std::optional<uint64_t>(), std::deque<uint64_t>{}},
            std::deque<sll_frame>{})});
    return v;
  }

  static const bool &test_not_final() {
    static const bool v = sll_final_config(sll_subparser{
        std::deque<uint64_t>{},
        std::make_pair(
            sll_frame{std::make_optional<uint64_t>(UINT64_C(5)),
                      [](auto _a0, auto _a1) {
                        _a1.push_front(_a0);
                        return _a1;
                      }(UINT64_C(1), std::deque<uint64_t>{})},
            [](auto _a0, auto _a1) {
              _a1.push_front(_a0);
              return _a1;
            }(sll_frame{std::optional<uint64_t>(), std::deque<uint64_t>{}},
              std::deque<sll_frame>{}))});
    return v;
  }
};
} // namespace SllPairCastDeque
