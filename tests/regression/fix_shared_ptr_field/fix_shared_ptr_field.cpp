#include "fix_shared_ptr_field.h"

FixSharedPtrField::wrapper
FixSharedPtrField::wrap_list(const FixSharedPtrField::mylist &l) {
  return wrapper::wrap(l);
}
