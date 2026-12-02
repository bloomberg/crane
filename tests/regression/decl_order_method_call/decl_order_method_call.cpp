#include "decl_order_method_call.h"

std::optional<List<Rv>> Regs::write_r(const List<Rv> &l, uint64_t i,
                                      const Rv &x) {
  return replace_nth<Rv>(l, i, x);
}
