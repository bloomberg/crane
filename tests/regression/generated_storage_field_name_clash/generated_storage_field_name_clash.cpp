#include "generated_storage_field_name_clash.h"

bool GeneratedStorageFieldNameClash::is_flag(
    const GeneratedStorageFieldNameClash::d_v_ &x) {
  if (std::holds_alternative<GeneratedStorageFieldNameClash::d_v_::Empty>(x.v())) {
    return false;
  } else {
    const auto &[b] =
        std::get<GeneratedStorageFieldNameClash::d_v_::Flag>(x.v());
    return b;
  }
}
