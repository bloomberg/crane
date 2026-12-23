#include "rank2_stored_function_called.h"

uint64_t Rank2StoredFunctionCalled::through_match(
    const Rank2StoredFunctionCalled::r &b) {
  const auto &h = b.run;
  return u_option([=]<typename X>(std::type_identity<X>,
                                  const std::optional<X> &x)
                      -> std::optional<X> {
    return crane_convert<std::optional<X>>(
        h(crane_convert<std::optional<crane::obj>>(x)));
  });
}
