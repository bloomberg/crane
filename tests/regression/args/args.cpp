#include "args.h"

uint64_t ArgsTest::count(const List<std::string> &x) { return x.length(); }

void ArgsTest::main() {
  std::string name =
      crane::arguments.empty() ? std::string()
                               : std::string(crane::arguments.front());
  List<std::string> argv_ = List<std::string>::nil();
  std::size_t count0 = crane::arguments.size();
  while (count0 > 1) {
    --count0;
    argv_ =
        List<std::string>::cons(crane::arguments.at(count0), std::move(argv_));
  }
  std::cout << [&]() -> std::string {
    if (static_cast<int64_t>(std::string_view{name}.size()) == INT64_C(0)) {
      return "no name ";
    }
    return "named ";
  }();
  std::cout << std::to_string(count(argv_)) << '\n';
}

#include "crane_args.h"

int main(int argc, char **argv) {
  crane::arguments.assign(argv, argv + argc);
  ArgsTest::main();
  return 0;
}
