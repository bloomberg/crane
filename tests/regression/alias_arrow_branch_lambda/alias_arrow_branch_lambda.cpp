#include "alias_arrow_branch_lambda.h"

AliasArrowBranchLambda::st<uint64_t>
AliasArrowBranchLambda::g(bool b, const List<uint64_t> &) {
  return b ? sret<uint64_t>(6) : sret<uint64_t>(4);
}
