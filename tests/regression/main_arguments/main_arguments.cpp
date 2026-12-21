#include "main_arguments.h"

void Echo::print_all(const List<std::string> &l) {
  const List<std::string> *cur_l = &l;
  while (const auto *c = std::get_if<List<std::string>::Cons>(&cur_l->v())) {
    const auto &[s, l0] = *c;
    std::cout << "[";
    std::cout << s;
    std::cout << "]" << '\n';
    cur_l = l0.get();
  }
}

int main(int argc, char **argv) {
  crane::arguments.assign(argv, argv + argc);
  List<std::string> _bind_result = List<std::string>::nil();
  std::size_t count = crane::arguments.size();
  while (count > 1) {
    --count;
    _bind_result = List<std::string>::cons(crane::arguments.at(count),
                                           std::move(_bind_result));
  }
  Echo::print_all(_bind_result);
  return 0;
}
