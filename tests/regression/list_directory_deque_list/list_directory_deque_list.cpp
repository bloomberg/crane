#include "list_directory_deque_list.h"

uint64_t ListDirectoryDequeList::t() {
  std::deque<std::string> l;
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
  if (l.empty()) {
    return 0;
  } else {
    const std::string &_x = l.front();
    std::deque<std::string> _x0 =
        std::deque<std::string>(l.begin() + 1, l.end());
    return 1;
  }
}
