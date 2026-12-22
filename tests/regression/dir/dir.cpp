#include "dir.h"

bool Dir::make_dir(const std::string &path) {
  std::error_code ec;
  std::filesystem::create_directories(path, ec);
  return !ec;
}

bool Dir::remove_dir(const std::string &path) {
  std::error_code ec;
  std::filesystem::remove_all(path, ec);
  return !ec;
}

std::string Dir::get_cwd() {
  std::error_code ec;
  auto dir = std::filesystem::current_path(ec);
  return ec ? std::string() : dir.string();
}

List<std::string> Dir::list_dir(const std::string &path) {
  List<std::string> entries;
  {
    std::error_code ec;
    std::size_t count = 0;
    std::filesystem::directory_iterator entry(path, ec);
    while (!ec && entry != std::filesystem::directory_iterator() &&
           count < 65536) {
      crane::push_front(entries, entry->path().filename().string());
      entry.increment(ec);
      ++count;
    }
  }
  return entries;
}
