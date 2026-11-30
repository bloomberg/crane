#include "block_template_types.h"

uint64_t BlockTemplateTypes::test_read_nat() {
  uint64_t n;
  std::cin >> n;
  return n + 1;
}

std::string BlockTemplateTypes::test_is_positive() {
  uint64_t n;
  std::cin >> n;
  bool b;
  b = (n > 0u);
  return [&]() -> std::string {
    if (b) {
      return "positive";
    }
    return "zero";
  }();
}

uint64_t BlockTemplateTypes::test_parse_nat() {
  std::string s;
  std::getline(std::cin, s);
  uint64_t n;
  n = static_cast<unsigned int>(std::stoul(s));
  return n + 2;
}

std::string BlockTemplateTypes::test_mixed() {
  std::string name;
  std::getline(std::cin, name);
  uint64_t n;
  std::cin >> n;
  bool b;
  b = (n > 0u);
  return (name + [&]() -> std::string {
    if (b) {
      return " wins";
    }
    return " loses";
  }())
             .substr(0, 16777211);
}

uint64_t BlockTemplateTypes::test_nat_arith() {
  uint64_t a;
  std::cin >> a;
  uint64_t b;
  std::cin >> b;
  return a + b;
}
