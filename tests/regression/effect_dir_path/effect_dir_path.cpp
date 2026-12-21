#include "effect_dir_path.h"

std::optional<std::string> EffectDirPath::first_file(const std::string &path) {
  List<std::string> files = List<std::string>::nil();
  {
    std::error_code ec;
    std::size_t count = 0;
    std::filesystem::directory_iterator entry(path, ec);
    while (!ec && entry != std::filesystem::directory_iterator() &&
           count < 65536) {
      files = List<std::string>::cons(entry->path().filename().string(),
                                      std::move(files));
      entry.increment(ec);
      ++count;
    }
  }
  if (std::holds_alternative<List<std::string>::Nil>(files.v())) {
    return std::optional<std::string>();
  }
  auto &[x, _] = std::get<List<std::string>::Cons>(files.v_mut());
  return std::make_optional<std::string>(std::move(x));
}

void EffectDirPath::save_cwd() {
  std::error_code ec;
  auto dir = std::filesystem::current_path(ec);
  std::string cwd = ec ? std::string() : dir.string();
  setenv(std::string("CWD").c_str(), cwd.c_str(), 1);
}

std::optional<std::string>
EffectDirPath::check_and_list(const std::string &path) {
  std::error_code ec;
  bool isdir = std::filesystem::is_directory(path, ec);
  if (isdir) {
    return first_file(path);
  }
  return std::optional<std::string>();
}

void EffectDirPath::show_absolute(const std::string &path) {
  std::error_code ec;
  auto resolved = std::filesystem::absolute(path, ec);
  std::string abs = ec ? std::string() : resolved.string();
  std::cout << abs << '\n';
}

std::string EffectDirPath::classify_path(const std::string &path) {
  std::error_code ec;
  bool isdir = std::filesystem::is_directory(path, ec);
  std::error_code ec0;
  bool isfile = std::filesystem::is_regular_file(path, ec0);
  if (isdir) {
    return "directory";
  }
  if (isfile) {
    return "file";
  }
  return "other";
}

std::string EffectDirPath::create_and_report(const std::string &path) {
  std::error_code ec;
  std::filesystem::create_directories(path, ec);
  bool ok = !ec;
  if (ok) {
    std::cout << "Created" << '\n';
    return "created";
  }
  std::cout << "Already exists" << '\n';
  return "exists";
}

uint64_t EffectDirPath::count_entries(const List<std::string> &dirs,
                                      uint64_t acc) {
  if (std::holds_alternative<List<std::string>::Nil>(dirs.v())) {
    return acc;
  }
  const auto &[d, rest] = std::get<List<std::string>::Cons>(dirs.v());
  List<std::string> files = List<std::string>::nil();
  {
    std::error_code ec;
    std::size_t count = 0;
    std::filesystem::directory_iterator entry(d, ec);
    while (!ec && entry != std::filesystem::directory_iterator() &&
           count < 65536) {
      files = List<std::string>::cons(entry->path().filename().string(),
                                      std::move(files));
      entry.increment(ec);
      ++count;
    }
  }
  uint64_t n = files.length();
  return count_entries(*rest, acc + n);
}

void EffectDirPath::cleanup(const std::string &path) {
  std::error_code ec;
  std::filesystem::remove_all(path, ec);
  bool _x = !ec;
  std::cout << "cleaned up" << '\n';
}
