#include "concept_qualify_args.h"

uint64_t ConceptQualifyArgs::NatElems::head_or(uint64_t d) {
  auto &&_sv = elements;
  if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
    return d;
  } else {
    const auto &[x, _] = std::get<List<uint64_t>::Cons>(_sv.v());
    return x;
  }
}
