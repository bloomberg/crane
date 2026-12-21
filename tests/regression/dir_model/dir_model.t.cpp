// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// The model of folders against real ones: each script's answers were computed
// in Rocq, and are compared with what the file system answers.
#include <dir_model.h>

#include <cstdint>
#include <filesystem>
#include <iostream>
#include <random>
#include <string>

int main() {
  namespace fs = std::filesystem;
  int testStatus = 0;
  if (Scripts::script_count == 0) {
    ++testStatus;
  }
  std::random_device random;
  const fs::path before = fs::current_path();
  const fs::path root = fs::temp_directory_path() /
                        ("crane_dir_model_" + std::to_string(random()) +
                         std::to_string(random()));
  for (uint64_t i = 0; i < Scripts::script_count; ++i) {
    const fs::path home = root / std::to_string(i) / "work" / "home";
    fs::create_directories(home);
    fs::current_path(home);
    if (const auto differs = Scripts::replay(i)) {
      std::cout << "script " << i << ": the answer numbered " << *differs
                << " is not the model's" << std::endl;
      ++testStatus;
    }
  }
  fs::current_path(before);
  fs::remove_all(root);
  std::cout << (testStatus ? "FAIL" : "PASS") << ": dir_model\n";
  return testStatus;
}
