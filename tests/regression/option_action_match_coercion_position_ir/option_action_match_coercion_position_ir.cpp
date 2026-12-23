#include "option_action_match_coercion_position_ir.h"

std::optional<std::string>
OptionActionMatchCoercionPositionIr::f(const List<bool> &l) {
  std::string s;
  if (std::holds_alternative<List<bool>::Nil>(l.v())) {
    crane::fn<std::string(std::monostate)> m =
        [](std::monostate) { return std::string("hey"); };
    s = m(std::monostate{});
  } else {
    s = orelse<std::string>(
        [](std::monostate) {
          std::string line;
          std::optional<std::string> result0 = std::getline(std::cin,
                                                            line)
              ? std::optional<std::string>(std::move(line))
              : std::optional<std::string>();
          return result0;
        },
        [](std::monostate) {
          std::string result;
          std::getline(std::cin, result);
          return result;
        });
  }
  return std::make_optional<std::string>(std::move(s));
}

uint64_t OptionActionMatchCoercionPositionIr::t() {
  std::optional<std::string> o = f(List<bool>::nil());
  if (o.has_value()) {
    return 1;
  }
  return 0;
}
