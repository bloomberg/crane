#include "ptr_word.h"

uint64_t PtrWord::size(const PtrWord::tree &t) {
  if (crane::holds_alternative<PtrWord::tree::Leaf>(t.v())) {
    return 1;
  } else {
    const auto &[l, r] = crane::get<PtrWord::tree::Node>(t.v());
    return size(*l) + size(*r);
  }
}
