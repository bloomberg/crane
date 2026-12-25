#include "SllPairCast.h"
#include <variant>

#include "Datatypes.h"

namespace SllPairCast {
bool SllPairCast::sll_final_config(const SllPairCast::sll_subparser &sp) {
  const crane::obj &_x = sp.sll_pred;
  const std::pair<SllPairCast::sll_frame,
                  Datatypes::List<SllPairCast::sll_frame>> &sll_stk0 =
      sp.sll_stk;
  const auto &[s, l] = sll_stk0;
  std::optional<uint64_t> fr_ret0 = s.fr_ret;
  const Datatypes::List<uint64_t> &fr_suf0 = s.fr_suf;
  if (fr_ret0.has_value()) {
    return false;
  }
  if (std::holds_alternative<Datatypes::List<uint64_t>::Cons>(fr_suf0.v())) {
    return false;
  }
  if (std::holds_alternative<Datatypes::List<SllPairCast::sll_frame>::Nil>(
          l.v())) {
    return true;
  }
  return false;
}
} // namespace SllPairCast
