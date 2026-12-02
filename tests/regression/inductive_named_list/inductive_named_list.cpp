#include "inductive_named_list.h"

uint64_t InductiveNamedList::len(const InductiveNamedList::List_ &l) {
  if (std::holds_alternative<InductiveNamedList::List_::LNil>(l.v())) {
    return 0;
  } else {
    const auto &[_, r] = std::get<InductiveNamedList::List_::LCons>(l.v());
    return len(*r) + 1;
  }
}
