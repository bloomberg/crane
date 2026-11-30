#include "sigt_leaf_list_dispatch.h"

bool wrap_list(const List<uint64_t> &) { return true; }

domty run(const SigT<uint64_t, crane::fn<crane::obj(std::monostate)>> &e) {
  return e.projT2()(std::monostate{});
}

bool check() {
  return wrap_list(
      List<uint64_t>(crane::any_cast<List<crane::obj>>(run(entry_trees))));
}
