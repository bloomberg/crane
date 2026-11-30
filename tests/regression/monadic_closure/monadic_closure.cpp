#include "monadic_closure.h"

int64_t MonadicClosure::capture_bind() {
  std::string line;
  std::getline(std::cin, line);
  crane::fn<int64_t(uint64_t)> f = [=, line = std::move(line)](uint64_t) {
    return static_cast<int64_t>(std::string_view{line}.size());
  };
  auto _once1 = f(UINT64_C(0));
  auto _once2 = f(UINT64_C(1));
  return static_cast<int64_t>(
      (static_cast<uint64_t>(_once1) + static_cast<uint64_t>(_once2)) &
      UINT64_C(9223372036854775807));
}

int64_t MonadicClosure::test_apply_after() {
  return apply_after_effect<std::string, int64_t>(
      [](std::string _x0) -> int64_t {
        return static_cast<int64_t>(std::string_view{_x0}.size());
      },
      []() -> std::string {
        std::string _r;
        std::getline(std::cin, _r);
        return _r;
      }());
}

crane::fn<std::string(std::string)> MonadicClosure::make_greeter() {
  std::string prefix;
  std::getline(std::cin, prefix);
  return [=, prefix = std::move(prefix)](const std::string &name) {
    return (prefix + name).substr(0, 16777211);
  };
}

int64_t MonadicClosure::test_with_length() {
  return with_length([](int64_t n) {
    return static_cast<int64_t>((static_cast<uint64_t>(n) + 1) &
                                UINT64_C(9223372036854775807));
  });
}

int64_t MonadicClosure::nested_capture() {
  std::string a;
  std::getline(std::cin, a);
  std::string b;
  std::getline(std::cin, b);
  int64_t la = static_cast<int64_t>(std::string_view{a}.size());
  int64_t lb = static_cast<int64_t>(std::string_view{b}.size());
  return static_cast<int64_t>(
      (static_cast<uint64_t>(la) + static_cast<uint64_t>(lb)) &
      UINT64_C(9223372036854775807));
}

uint64_t MonadicClosure::test_count() {
  return count_matching(
      [](const std::string &s) {
        return static_cast<int64_t>(std::string_view{s}.size()) == INT64_C(0);
      },
      List<std::string>::cons(
          "a", List<std::string>::cons(
                   "",
                   List<std::string>::cons("bc", List<std::string>::nil()))));
}

int64_t MonadicClosure::let_effect_capture() {
  std::string line;
  std::getline(std::cin, line);
  int64_t len = static_cast<int64_t>(std::string_view{line}.size());
  std::cout << line << '\n';
  return len;
}

std::pair<int64_t, int64_t> MonadicClosure::two_closures() {
  std::string a;
  std::getline(std::cin, a);
  std::string b;
  std::getline(std::cin, b);
  int64_t la = static_cast<int64_t>(std::string_view{a}.size());
  int64_t lb = static_cast<int64_t>(std::string_view{b}.size());
  return std::make_pair(la, lb);
}
