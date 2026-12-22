#include "str_push_literal.h"

std::string StrPushLiteral::f(bool b) {
  return ([&]() -> std::string {
    if (b) {
      return "a";
    }
    return "b";
  }() + static_cast<char>(INT64_C(66)))
      .substr(0, 16777211);
}
