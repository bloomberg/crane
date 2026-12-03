#include "main_entrypoint.h"

void MainEntrypoint::main() { std::cout << "hello from main" << '\n'; }

int main() {
  MainEntrypoint::main();
  return 0;
}
