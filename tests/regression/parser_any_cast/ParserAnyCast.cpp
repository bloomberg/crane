#include "ParserAnyCast.h"
#include <utility>

#include "Ascii.h"
#include "Datatypes.h"
#include "List.h"
#include "ListDef.h"
#include "Specif.h"
#include "String_.h"

namespace ParserAnyCast {
ParserAnyCast::Tag ParserAnyCast::get_tag(const ParserAnyCast::entry &x) {
  return x.projT1();
}

Datatypes::List<ParserAnyCast::Tag> ParserAnyCast::process_entries(
    const Datatypes::List<Specif::SigT<ParserAnyCast::Tag, crane::obj>> &es) {
  return ListDef::map<ParserAnyCast::entry, ParserAnyCast::Tag>(get_tag, es);
}

uint64_t ParserAnyCast::get_a_value(
    const Specif::SigT<ParserAnyCast::Tag, crane::obj> &e) {
  const auto &[x, n] = e;
  switch (x) {
  case Tag::A: {
    return crane::any_cast<uint64_t>(n);
  }
  case Tag::B: {
    return 0;
  }
  default:
    std::unreachable();
  }
}

uint64_t ParserAnyCast::sum_a_entries(
    const Datatypes::List<Specif::SigT<ParserAnyCast::Tag, crane::obj>> &es) {
  return List::fold_left<uint64_t, ParserAnyCast::entry>(
      [](uint64_t acc, const auto &e) { return acc + get_a_value(e); },
      es,
      UINT64_C(0));
}

ParserAnyCast::Label
ParserAnyCast::get_entry_label(const ParserAnyCast::labeled_entry &x) {
  return x.projT1();
}
} // namespace ParserAnyCast
