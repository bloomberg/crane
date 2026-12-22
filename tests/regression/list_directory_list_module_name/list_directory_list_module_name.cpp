#include "list_directory_list_module_name.h"

uint64_t ListDirectoryListModuleName::t() {
  List::list<std::string> l;
  {
    std::error_code ec;
    std::size_t count = 0;
    std::filesystem::directory_iterator entry(std::string("."), ec);
    while (!ec && entry != std::filesystem::directory_iterator() &&
           count < 65536) {
      crane::push_front(l, entry->path().filename().string());
      entry.increment(ec);
      ++count;
    }
  }
  return crane::holds_alternative<List::list<std::string>::Nil>(
      List::rev<std::string>(std::move(l)).v()) ? UINT64_C(0) : UINT64_C(1);
}
