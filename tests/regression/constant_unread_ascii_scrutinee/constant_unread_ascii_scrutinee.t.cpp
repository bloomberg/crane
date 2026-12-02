#include <constant_unread_ascii_scrutinee.h>
#include <iostream>
int main() {
  std::cout << ConstantUnreadAsciiScrutinee::t << "\n";
  return ConstantUnreadAsciiScrutinee::t == 3 ? 0 : 1;
}
