#include "record_with_type_field.h"

RecordWithTypeField::ty
RecordWithTypeField::fold3(const RecordWithTypeField::alg &a,
                           RecordWithTypeField::ty x) {
  return a.op(x, a.op(x, a.unit_));
}
