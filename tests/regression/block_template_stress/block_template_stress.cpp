#include "block_template_stress.h"

List<std::string> BlockTemplateStress::read_n_lines(uint64_t n) {
  if (n <= 0) {
    return List<std::string>::nil();
  }
  uint64_t n_ = n - 1;
  std::string line;
  std::getline(std::cin, line);
  return List<std::string>::cons(std::move(line), read_n_lines(n_));
}

std::string BlockTemplateStress::conditional_read(bool do_read) {
  if (do_read) {
    std::string s;
    std::getline(std::cin, s);
    return (s + std::string("!")).substr(0, 16777211);
  }
  return "skipped";
}

uint64_t BlockTemplateStress::read_and_add() {
  uint64_t n;
  std::cin >> n;
  return n + 1;
}

std::string BlockTemplateStress::branch_read(uint64_t choice) {
  if (choice <= 0) {
    std::string a;
    std::getline(std::cin, a);
    return (std::string("zero: ") + a).substr(0, 16777211);
  }
  uint64_t n = choice - 1;
  if (n <= 0) {
    std::string b;
    std::getline(std::cin, b);
    return (std::string("one: ") + b).substr(0, 16777211);
  }
  std::string c;
  std::getline(std::cin, c);
  return (std::string("other: ") + c).substr(0, 16777211);
}

uint64_t BlockTemplateStress::read_two_nats() {
  uint64_t a;
  std::cin >> a;
  uint64_t b;
  std::cin >> b;
  return a + b;
}

void BlockTemplateStress::block_result_as_arg() {
  uint64_t _x;
  std::cin >> _x;
  std::string s;
  std::getline(std::cin, s);
  std::cout << (s + std::string(" read")).substr(0, 16777211) << '\n';
}

List<std::string>
BlockTemplateStress::read_files(const List<std::string> &paths) {
  if (std::holds_alternative<typename List<std::string>::Nil>(paths.v())) {
    return List<std::string>::nil();
  } else {
    const auto &[a0, a1] =
        std::get<typename List<std::string>::Cons>(paths.v());
    std::string content;
    {
      std::ifstream _f(a0);
      if (_f.good()) std::getline(_f, content);
      else content = a0;
    };
    return List<std::string>::cons(std::move(content), read_files(*a1));
  }
}

std::string BlockTemplateStress::interleaved_void() {
  std::cout << std::string("Enter name:") << '\n';
  std::string name;
  std::getline(std::cin, name);
  std::cout << (std::string("Hello, ") + name).substr(0, 16777211) << '\n';
  std::cout << std::string("Enter age:") << '\n';
  std::string age;
  std::getline(std::cin, age);
  return (name + (std::string(" is ") + age).substr(0, 16777211)).substr(
                                            0, 16777211);
}
