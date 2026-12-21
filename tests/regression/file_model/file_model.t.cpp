// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// The model of files against real ones: each script's answers were computed
// in Rocq, and are compared with what the files answer.  Then insertion and
// deletion in files of many blocks, against std::string's.
#include <file_model.h>

#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <iterator>
#include <optional>
#include <random>
#include <string>

namespace {

namespace fs = std::filesystem;

int testStatus = 0;

void check(bool ok, const std::string &what) {
  if (!ok) {
    std::cout << "failed: " << what << std::endl;
    if (testStatus < 100) {
      ++testStatus;
    }
  }
}

void check_script(const char *name, std::optional<uint64_t> differs) {
  check(!differs, std::string(name) + ": the answer numbered " +
                      std::to_string(differs.value_or(0)) + " is not the model's");
}

std::string contents(const std::string &path) {
  std::ifstream in(path, std::ios::binary);
  return {std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>()};
}

void fill(const std::string &path, const std::string &bytes) {
  std::ofstream(path, std::ios::binary) << bytes;
}

void test_blocks(const std::string &p) {
  std::mt19937 random(11);
  const auto some = [&](std::size_t n) {
    std::string s;
    while (s.size() < n) {
      s.push_back(static_cast<char>(random()));
    }
    return s;
  };
  const std::size_t block = 65536;
  // Around whole numbers of blocks, moved by less than one, one, and more.
  for (std::size_t size : {std::size_t{0}, std::size_t{1}, block - 1, block,
                           block + 1, 3 * block, 3 * block + 17}) {
    const std::string bytes = some(size);
    for (std::size_t gap : {std::size_t{0}, std::size_t{1}, std::size_t{100},
                            block, block + 1, 2 * block + 5}) {
      const std::string added = some(gap);
      for (std::size_t at : {std::size_t{0}, std::size_t{1}, size / 2, size}) {
        if (at > size) {
          continue;
        }
        const std::string where = std::to_string(gap) + " at " +
                                  std::to_string(at) + " of " +
                                  std::to_string(size);
        fill(p, bytes);
        check(Scripts::insert_in(p, at, added), "insert " + where);
        check(contents(p) == std::string(bytes).insert(at, added),
              "contents after insert " + where);
        check(Scripts::delete_in(p, at, gap) && contents(p) == bytes,
              "delete inserted " + where);
        check(Scripts::delete_in(p, at, gap), "delete " + where);
        check(contents(p) == std::string(bytes).erase(at, gap),
              "contents after delete " + where);
      }
    }
  }
  // Past the end: a gap of zeros, and nothing to delete.
  fill(p, "ab");
  check(Scripts::insert_in(p, 4, "c") && contents(p) == std::string("ab\0\0c", 5),
        "insert past the end");
  check(Scripts::delete_in(p, 5, 9) && fs::file_size(p) == 5,
        "delete past the end");
  check(Scripts::delete_in(p, 1, INT64_MAX) && contents(p) == "a",
        "delete all that follows");
  fs::remove(p);
  check(!Scripts::insert_in(p, 0, "x") && !Scripts::delete_in(p, 0, 1) &&
            !fs::exists(p),
        "no file");
}

} // namespace

int main() {
  std::random_device random;
  const fs::path dir = fs::temp_directory_path() /
                       ("crane_file_model_" + std::to_string(random()) +
                        std::to_string(random()));
  fs::create_directory(dir);
  const std::string file = (dir / "file").string();
  check_script("editing", Scripts::replay_editing(file));
  check_script("reading", Scripts::replay_reading(file));
  check_script("appending", Scripts::replay_appending(file));
  check_script("paths", Scripts::replay_paths(dir.string()));
  test_blocks(file);
  fs::remove_all(dir);

  std::cout << (testStatus ? "FAIL" : "PASS") << ": file_model\n";
  return testStatus;
}
