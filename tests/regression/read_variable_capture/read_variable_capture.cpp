#include "read_variable_capture.h"

std::string ReadVariableCapture::read_literal() {
  std::string contents;
  {
    std::ifstream file(std::string("file.txt"));
    if (file) {
      contents.assign(std::istreambuf_iterator<char>(file),
                      std::istreambuf_iterator<char>());
    } else {
      std::cerr << "Failed to open file " << "file.txt" << '\n';
    }
  }
  return contents;
}

std::string ReadVariableCapture::read_variable(const std::string &path) {
  std::string contents;
  {
    std::ifstream file(path);
    if (file) {
      contents.assign(std::istreambuf_iterator<char>(file),
                      std::istreambuf_iterator<char>());
    } else {
      std::cerr << "Failed to open file " << path << '\n';
    }
  }
  return contents;
}

std::string ReadVariableCapture::read_and_check(const std::string &path) {
  std::error_code ec;
  bool ok = std::filesystem::exists(path, ec);
  if (ok) {
    std::string contents;
    {
      std::ifstream file(path);
      if (file) {
        contents.assign(std::istreambuf_iterator<char>(file),
                        std::istreambuf_iterator<char>());
      } else {
        std::cerr << "Failed to open file " << path << '\n';
      }
    }
    return contents;
  }
  return "";
}
