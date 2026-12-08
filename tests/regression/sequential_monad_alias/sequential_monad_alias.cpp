#include "sequential_monad_alias.h"

void SequentialMonadAlias::aliased() { std::cout << "aliased" << '\n'; }

void SequentialMonadAlias::direct() { std::cout << "direct" << '\n'; }

void SequentialMonadAlias::both() {
  aliased();
  direct();
}
