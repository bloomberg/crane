#include <loop_variable_dead_store_chain.h>

#include <iostream>

int main() {
  std::cout << LoopVariableDeadStoreChain::t << std::endl;
  return LoopVariableDeadStoreChain::t == 0 ? 0 : 1;
}
