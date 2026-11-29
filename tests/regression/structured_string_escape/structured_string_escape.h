#pragma once

#include <string>
#include <string_view>

struct StructuredStringEscape {
  static inline const std::string marked_literal =
      "\303\251" + std::string("x");
  static std::string marked(const std::string &s);
};
