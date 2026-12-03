#include "decode_list.h"

DecodeList::instruction DecodeList::decode(uint64_t b1, uint64_t b2) {
  return b1 == 0 ? instruction::nop() : instruction::ldm(b2 % 16);
}

List<DecodeList::instruction>
DecodeList::decode_list(const List<uint64_t> &bytes) {
  if (std::holds_alternative<List<uint64_t>::Nil>(bytes.v())) {
    return List<DecodeList::instruction>::nil();
  }
  const auto &[b1, l] = std::get<List<uint64_t>::Cons>(bytes.v());
  if (std::holds_alternative<List<uint64_t>::Nil>(l->v())) {
    return List<DecodeList::instruction>::nil();
  }
  const auto &[b2, rest] = std::get<List<uint64_t>::Cons>(l->v());
  return List<DecodeList::instruction>::cons(decode(b1, b2),
                                             decode_list(*rest));
}
