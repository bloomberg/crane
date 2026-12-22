#include "path.h"

std::string Path::abs_path(const std::string &p) {
  std::error_code ec;
  auto resolved = std::filesystem::absolute(p, ec);
  return ec ? std::string() : resolved.string();
}

std::string Path::canon_path(const std::string &p) {
  std::error_code ec;
  auto resolved = std::filesystem::canonical(p, ec);
  return ec ? std::string() : resolved.string();
}

std::string Path::rel_path(const std::string &p) {
  std::error_code ec;
  auto whole = std::filesystem::absolute(p, ec);
  auto resolved =
      ec ? std::filesystem::path() : std::filesystem::relative(whole, ec);
  return ec ? std::string() : resolved.string();
}

bool Path::check_is_dir(const std::string &p) {
  std::error_code ec;
  return std::filesystem::is_directory(p, ec);
}

bool Path::check_is_file(const std::string &p) {
  std::error_code ec;
  return std::filesystem::is_regular_file(p, ec);
}
