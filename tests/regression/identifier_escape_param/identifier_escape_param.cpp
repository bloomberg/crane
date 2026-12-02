#include "identifier_escape_param.h"

uint64_t IdentifierEscapeParam::id_from_param(uint64_t double_) {
  return double_;
}

uint64_t IdentifierEscapeParam::add_one_from_param(uint64_t double_) {
  return id_from_param(double_) + 1;
}
