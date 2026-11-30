#include "module_local_return_type.h"

ModuleLocalReturnType::M::t ModuleLocalReturnType::make(uint64_t n) {
  return M::t::c(n);
}
