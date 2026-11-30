#include "stream_match_sv_redefinition.h"

StreamMatchSvRedefinition::stream
StreamMatchSvRedefinition::sconst(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> typename StreamMatchSvRedefinition::stream::SCons {
        return {n, sconst(n)};
      });
}

List<uint64_t> ListDef::seq(uint64_t start, uint64_t len) {
  if (len <= 0) {
    return List<uint64_t>::nil();
  }
  uint64_t len0 = len - 1;
  return List<uint64_t>::cons(start, ListDef::seq((start + 1), len0));
}
