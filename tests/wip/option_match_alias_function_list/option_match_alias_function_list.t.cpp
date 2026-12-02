#include <option_match_alias_function_list.h>
#include <iostream>
int main() {
  std::cout << OptionMatchAliasFunctionList::t << "\n";
  return OptionMatchAliasFunctionList::t == 1 ? 0 : 1;
}
