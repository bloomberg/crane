#include "printing_function_in_list.h"

void PrintingFunctionInList::w(const std::string &s) { std::cout << s; }

uint64_t PrintingFunctionInList::t() {
  each<crane::fn<std::monostate(std::string)>>(
      [](const crane::fn<std::monostate(std::string)> &g) { return g("z"); },
      List<crane::fn<std::monostate(std::string)>>::cons(
          [](const std::string &x) {
            std::cout << x;
            return std::monostate{};
          },
          List<crane::fn<std::monostate(std::string)>>::cons(
              w, List<crane::fn<std::monostate(std::string)>>::nil())));
  return 1;
}

uint64_t PrintingFunctionInList::t_let() {
  crane::fn<std::monostate(std::string)> v = [](const std::string &s) {
    std::cout << s;
    return std::monostate{};
  };
  each<crane::fn<std::monostate(std::string)>>(
      [](const crane::fn<std::monostate(std::string)> &g) { return g("z"); },
      List<crane::fn<std::monostate(std::string)>>::cons(
          v, List<crane::fn<std::monostate(std::string)>>::cons(
                 v, List<crane::fn<std::monostate(std::string)>>::nil())));
  return 1;
}
