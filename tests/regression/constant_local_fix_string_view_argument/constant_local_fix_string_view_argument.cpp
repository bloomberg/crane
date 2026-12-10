#include "constant_local_fix_string_view_argument.h"

std::string ConstantLocalFixStringViewArgument::k2(uint64_t n) {
  crane::fn<std::string(List<uint64_t>, std::string_view)> go =
      [](const List<uint64_t> &l, std::string_view acc_view) -> std::string {
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          return 0uz <= acc_view.size() ? std::string(acc_view.substr(0uz, 0uz))
                                        : std::string();
        }
        return "";
      };
  return go(List<uint64_t>::cons(n, List<uint64_t>::nil()),
            std::string_view("ab"));
}
