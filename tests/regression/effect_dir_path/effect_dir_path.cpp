#include "effect_dir_path.h"

std::optional<std::string> EffectDirPath::first_file(const std::string &path) {
  List<std::string> files = [&]() -> List<std::string> {
    auto result = List<std::string>::nil();
    std::error_code _ec;
    std::size_t _count = 0;
    std::filesystem::directory_iterator _it(std::filesystem::path(path), _ec),
    _end;
    for (; !_ec && _it != _end && _count < 65536; _it.increment(_ec),
         ++_count) {
      result = List<std::string>::cons(_it->path().filename().string(),
                                       std::move(result));
    }
    return result;
  }();
  if (std::holds_alternative<typename List<std::string>::Nil>(files.v_mut())) {
    return std::optional<std::string>();
  } else {
    auto &[a0, _] = std::get<typename List<std::string>::Cons>(files.v_mut());
    return std::make_optional<std::string>(std::move(a0));
  }
}

void EffectDirPath::save_cwd() {
  std::string cwd = [&]() -> std::string {
    std::error_code _ec;
    auto _p = std::filesystem::current_path(_ec);
    return _ec ? std::string{} : _p.string();
  }();
  setenv(std::string("CWD").c_str(), cwd.c_str(), 1);
}

std::optional<std::string>
EffectDirPath::check_and_list(const std::string &path) {
  bool isdir = [&]() -> bool {
    std::error_code _ec;
    return std::filesystem::is_directory(std::filesystem::path(path), _ec);
  }();
  if (isdir) {
    return first_file(path);
  }
  return std::optional<std::string>();
}

void EffectDirPath::show_absolute(const std::string &path) {
  std::string abs = [&]() -> std::string {
    std::error_code _ec;
    auto _r = std::filesystem::absolute(std::filesystem::path(path), _ec);
    return _ec ? std::string{} : _r.string();
  }();
  std::cout << abs << '\n';
}

std::string EffectDirPath::classify_path(const std::string &path) {
  bool isdir = [&]() -> bool {
    std::error_code _ec;
    return std::filesystem::is_directory(std::filesystem::path(path), _ec);
  }();
  bool isfile = [&]() -> bool {
    std::error_code _ec;
    return std::filesystem::is_regular_file(std::filesystem::path(path), _ec);
  }();
  if (isdir) {
    return "directory";
  }
  if (isfile) {
    return "file";
  }
  return "other";
}

std::string EffectDirPath::create_and_report(const std::string &path) {
  bool ok = [&]() -> bool {
    std::error_code _ec;
    std::filesystem::create_directories(std::filesystem::path(path), _ec);
    return !_ec;
  }();
  if (ok) {
    std::cout << std::string("Created") << '\n';
    return "created";
  }
  std::cout << std::string("Already exists") << '\n';
  return "exists";
}

uint64_t EffectDirPath::count_entries(const List<std::string> &dirs,
                                      uint64_t acc) {
  if (std::holds_alternative<typename List<std::string>::Nil>(dirs.v())) {
    return acc;
  } else {
    const auto &[a0, a1] = std::get<typename List<std::string>::Cons>(dirs.v());
    List<std::string> files = [&]() -> List<std::string> {
      auto result = List<std::string>::nil();
      std::error_code _ec;
      std::size_t _count = 0;
      std::filesystem::directory_iterator _it(std::filesystem::path(a0), _ec),
      _end;
      for (; !_ec && _it != _end && _count < 65536; _it.increment(_ec),
           ++_count) {
        result = List<std::string>::cons(_it->path().filename().string(),
                                         std::move(result));
      }
      return result;
    }();
    uint64_t n = files.length();
    return count_entries(*a1, acc + n);
  }
}

void EffectDirPath::cleanup(const std::string &path) {
  bool _x = [&]() -> bool {
    std::error_code _ec;
    std::filesystem::remove_all(std::filesystem::path(path), _ec);
    return !_ec;
  }();
  std::cout << std::string("cleaned up") << '\n';
}
