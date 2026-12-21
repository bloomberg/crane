#include "temp_file.h"

std::string TempFile::make_temp_file(const std::string &prefix) {
  std::string file;
  {
    std::string dir;
    std::string name = std::filesystem::path(prefix).filename().string();
    if (name.empty() || name == "." || name == "..") {
      name = "tmp";
    }
    auto base = std::filesystem::temp_directory_path();
    std::random_device random;
    auto made = false;
    while (!made) {
      dir =
          (base /
           (name + std::to_string(random()) +
            std::to_string(random())))
              .string();
      made = ::mkdir(dir.c_str(), 0700) == 0;
      if (!made && errno != EEXIST) {
        throw std::runtime_error("crane: failed to create temporary directory");
      }
    }
    file = dir + "/" + name;
    int fd = ::open(file.c_str(), O_CREAT | O_EXCL | O_RDWR, 0600);
    if (fd < 0) {
      throw std::runtime_error("crane: failed to create temporary file");
    }
    ::close(fd);
  }
  return file;
}

std::string TempFile::make_temp_dir(const std::string &prefix) {
  std::string dir;
  {
    std::string name = std::filesystem::path(prefix).filename().string();
    if (name.empty() || name == "." || name == "..") {
      name = "tmp";
    }
    auto base = std::filesystem::temp_directory_path();
    std::random_device random;
    auto made = false;
    while (!made) {
      dir =
          (base /
           (name + std::to_string(random()) +
            std::to_string(random())))
              .string();
      made = ::mkdir(dir.c_str(), 0700) == 0;
      if (!made && errno != EEXIST) {
        throw std::runtime_error("crane: failed to create temporary directory");
      }
    }
  }
  return dir;
}
