#include "sigt_record_field.h"

uint64_t SigtRecordField::peek(const SigtRecordField::boxed &b) {
  return b.size;
}
