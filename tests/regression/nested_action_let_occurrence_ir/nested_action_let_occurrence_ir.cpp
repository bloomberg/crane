#include "nested_action_let_occurrence_ir.h"

uint64_t NestedActionLetOccurrenceIr::t() {
  crane::fn<void(std::monostate)> a = [](std::monostate) {
    crane::fn<void(std::monostate)> b = [](std::monostate) {
      std::cout << "b";
      return std::monostate{};
    };
    b(std::monostate{});
    b(std::monostate{});
    return std::monostate{};
  };
  a(std::monostate{});
  a(std::monostate{});
  return 1;
}

void NestedActionLetOccurrenceIr::show(uint64_t n) {
  std::cout << [&]() -> std::string {
    if (n == 0) {
      return "5";
    }
    uint64_t n0 = n - 1;
    if (n0 == 0) {
      return "5";
    }
    uint64_t n1 = n0 - 1;
    if (n1 == 0) {
      return "5";
    }
    uint64_t n2 = n1 - 1;
    if (n2 == 0) {
      return "3";
    }
    uint64_t n3 = n2 - 1;
    if (n3 == 0) {
      return "4";
    }
    return "5";
  }();
}

uint64_t NestedActionLetOccurrenceIr::t_fun() {
  crane::fn<uint64_t(uint64_t)> f = [](uint64_t x) {
    crane::fn<uint64_t(uint64_t)> g = [](uint64_t y) {
      show(y);
      return y;
    };
    g(x);
    return g(UINT64_C(3));
  };
  f(UINT64_C(4));
  return f(UINT64_C(5));
}
