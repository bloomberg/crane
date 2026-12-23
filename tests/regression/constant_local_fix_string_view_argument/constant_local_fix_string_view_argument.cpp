#include "constant_local_fix_string_view_argument.h"

std::string ConstantLocalFixStringViewArgument::k2(uint64_t n) {
  List<uint64_t> l = List<uint64_t>::cons(n, List<uint64_t>::nil());
  std::string acc = "ab";
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return 0uz <= std::string_view{acc}.size() ? std::string(std::string_view{
                                                     acc}.substr(0uz, 0uz))
                                               : std::string();
  }
  return "";
}
