#include "bde_loop_acc_fn_std_string.h"

#include <bsl_concepts.h>
#include <bsl_functional.h>
#include <bsl_iostream.h>
#include <bsl_memory.h>
#include <bsl_optional.h>
#include <bsl_stdexcept.h>
#include <bsl_string.h>
#include <bsl_type_traits.h>
#include <bsl_variant.h>
#include <bsl_vector.h>

namespace BloombergLP {}

bsl::optional<crane::fn<bsl::string(unsigned int)>>
BdeLoopAccFnStdString::last_fn(
    bool b, const List<unsigned int> &l,
    bsl::optional<crane::fn<bsl::string(unsigned int)>> z) {
  if (bsl::holds_alternative<List<unsigned int>::Nil>(l.v())) {
    return z;
  } else {
    const auto &[d_a0, r] = bsl::get<List<unsigned int>::Cons>(l.v());
    const List<unsigned int> &r_value = *r;
    return last_fn(
        b, r_value,
        b ? bsl::make_optional<crane::fn<bsl::string(unsigned int)>>(
                crane::fn<bsl::string(unsigned int)>(
                    [](unsigned int) { return bsl::string("a"); }))
          : z);
  }
}
