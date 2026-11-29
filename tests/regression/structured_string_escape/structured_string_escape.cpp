#include "structured_string_escape.h"

std::string StructuredStringEscape::marked(const std::string &s) {
  return "\303\251" + (s + s).substr(0, 16777211);
}
