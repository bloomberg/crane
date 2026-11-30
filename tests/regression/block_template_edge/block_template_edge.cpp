#include "block_template_edge.h"

std::string BlockTemplateEdge::block_in_if() {
  bool b;
  b = true;
  return [&]() -> std::string {
    if (b) {
      return "yes";
    }
    return "no";
  }();
}

int64_t BlockTemplateEdge::block_in_arith() {
  std::string n;
  std::getline(std::cin, n);
  return static_cast<int64_t>(
      (static_cast<uint64_t>(static_cast<int64_t>(std::string_view{n}.size())) +
       1) &
      UINT64_C(9223372036854775807));
}

std::string BlockTemplateEdge::two_strings() {
  std::string a;
  std::getline(std::cin, a);
  std::string b;
  std::getline(std::cin, b);
  return (a + b).substr(0, 16777211);
}

uint64_t BlockTemplateEdge::block_unused() {
  std::string _x;
  std::getline(std::cin, _x);
  return 42;
}

int64_t BlockTemplateEdge::block_then_pure() {
  std::string s;
  std::getline(std::cin, s);
  int64_t n = static_cast<int64_t>(std::string_view{s}.size());
  return static_cast<int64_t>(
      (static_cast<uint64_t>(n) + static_cast<uint64_t>(n)) &
      UINT64_C(9223372036854775807));
}
