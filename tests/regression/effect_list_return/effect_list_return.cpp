#include "effect_list_return.h"

List<std::string> EffectListReturn::list_files(const std::string &path) {
  List<std::string> entries = List<std::string>::nil();
  {
    std::error_code ec;
    std::size_t count = 0;
    std::filesystem::directory_iterator entry(path, ec);
    while (!ec && entry != std::filesystem::directory_iterator() &&
           count < 65536) {
      entries = List<std::string>::cons(entry->path().filename().string(),
                                        std::move(entries));
      entry.increment(ec);
      ++count;
    }
  }
  return entries;
}

bool EffectListReturn::make_and_check(const std::string &path) {
  std::error_code ec;
  std::filesystem::create_directories(path, ec);
  return !ec;
}

std::pair<int64_t, std::string> EffectListReturn::timestamped_line() {
  int64_t t = static_cast<int64_t>(
      std::chrono::duration_cast<std::chrono::milliseconds>(
          std::chrono::system_clock::now().time_since_epoch())
          .count());
  std::string line;
  std::getline(std::cin, line);
  return std::make_pair(t, std::move(line));
}

std::string EffectListReturn::get_cwd() {
  std::error_code ec;
  auto dir = std::filesystem::current_path(ec);
  return ec ? std::string() : dir.string();
}

std::pair<bool, List<std::string>>
EffectListReturn::create_and_list(const std::string &dir) {
  std::error_code ec;
  std::filesystem::create_directories(dir, ec);
  bool ok = !ec;
  if (ok) {
    List<std::string> files = List<std::string>::nil();
    {
      std::error_code ec0;
      std::size_t count = 0;
      std::filesystem::directory_iterator entry(dir, ec0);
      while (!ec0 && entry != std::filesystem::directory_iterator() &&
             count < 65536) {
        files = List<std::string>::cons(entry->path().filename().string(),
                                        std::move(files));
        entry.increment(ec0);
        ++count;
      }
    }
    return std::make_pair(true, std::move(files));
  }
  return std::make_pair(false, List<std::string>::nil());
}
