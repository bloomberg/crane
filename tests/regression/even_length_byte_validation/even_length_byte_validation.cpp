#include "even_length_byte_validation.h"

bool EvenLengthByteValidation::valid_program(const List<uint64_t> &bytes) {
  auto length1 = bytes.length();
  return length1 % UINT64_C(2) == UINT64_C(0) &&
         bytes.forallb([](uint64_t b) { return b < 256; });
}
