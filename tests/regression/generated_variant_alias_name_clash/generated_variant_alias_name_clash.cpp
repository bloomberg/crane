#include "generated_variant_alias_name_clash.h"

bool GeneratedVariantAliasNameClash::is_flag(
    const GeneratedVariantAliasNameClash::variant_t0 &x) {
  if (std::holds_alternative<GeneratedVariantAliasNameClash::variant_t0::Empty>(
          x.v())) {
    return false;
  } else {
    const auto &[b] =
        std::get<GeneratedVariantAliasNameClash::variant_t0::Flag>(x.v());
    return b;
  }
}
