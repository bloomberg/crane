#include "list_convert_unrelated_elements.h"

Bool_ ListConvertUnrelatedElements::count(
    const List<ListConvertUnrelatedElements::pa> &l) {
  if (std::holds_alternative<List<ListConvertUnrelatedElements::pa>::Nil>(l.v())) {
    return Bool_::FALSE_;
  }
  return Bool_::TRUE_;
}
