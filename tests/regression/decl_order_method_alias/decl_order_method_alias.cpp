#include "decl_order_method_alias.h"

std::optional<rfile> RegFile::write_r(const rfile &l, uint64_t i, const Rv &x) {
  return replace_nth<Rv>(l, i, x);
}
