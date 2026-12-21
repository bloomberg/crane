// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// What the programs of SystemModelTest.v are proved to do, done.
#include <system_model.h>

#include <crane_args.h>

#include <chrono>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <iterator>
#include <sstream>
#include <string>

namespace {

int testStatus = 0;

void check(bool ok, const char *what) {
  if (!ok) {
    std::cerr << "failed: " << what << std::endl;
    ++testStatus;
  }
}

// What `run` prints, reading `input`.
template <typename F> std::string printed(const std::string &input, F run) {
  std::istringstream in(input);
  std::ostringstream out;
  auto *const old_in = std::cin.rdbuf(in.rdbuf());
  auto *const old_out = std::cout.rdbuf(out.rdbuf());
  std::cin.clear();
  run();
  std::cin.clear();
  std::cin.rdbuf(old_in);
  std::cout.rdbuf(old_out);
  return out.str();
}

long long now() {
  return std::chrono::duration_cast<std::chrono::milliseconds>(
             std::chrono::steady_clock::now().time_since_epoch())
      .count();
}

} // namespace

int main() {
  const std::string path =
      (std::filesystem::temp_directory_path() /
       ("crane_system_model_" + std::to_string(now()) + ".txt"))
          .string();
  std::ofstream(path) << "text\n";
  // This main is not Crane's, so it records the arguments itself.
  crane::arguments = {"program", path, "header\n"};
  check(printed("", SystemModelTest::add_header) == "added\n", "says so");
  {
    std::ifstream file(path);
    check(std::string(std::istreambuf_iterator<char>(file), {}) ==
              "header\ntext\n",
          "the header is before the text");
  }
  std::filesystem::remove(path);
  check(printed("", SystemModelTest::add_header) == "no such file\n",
        "no file");
  crane::arguments = {"program"};
  check(printed("", SystemModelTest::add_header) == "usage: path header\n",
        "no arguments");

  const auto start = now();
  long long shown = 0;
  check(printed("one\ntwo\n", [&] { shown = SystemModelTest::slow_echo(20); }) ==
            "one\n",
        "a line back");
  check(shown >= start + 20 && shown <= now(), "after the delay");

  std::cout << (testStatus ? "FAIL" : "PASS") << ": system_model\n";
  return testStatus;
}
