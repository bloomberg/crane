#include <rank3_callback_takes_generic_lambda.h>

#include <cassert>

int main() {
  assert(Rank3CallbackTakesGenericLambda::t1 == 13u);
  assert(Rank3CallbackTakesGenericLambda::t2 == 17u);
  assert(Rank3CallbackTakesGenericLambda::t3 == 95u);
  assert(Rank3CallbackTakesGenericLambda::t4 == 565u);
  assert(Rank3CallbackTakesGenericLambda::t5 == 16u);
  assert(Rank3CallbackTakesGenericLambda::t6 == 6u);
  return 0;
}
