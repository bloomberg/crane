// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// What the programs of EffectModels.v are proved to do, done.
#include <effect_models.h>

#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <filesystem>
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

std::string parrot(const std::string &input, std::string &rest) {
  std::istringstream in(input);
  std::ostringstream out;
  auto *const old_in = std::cin.rdbuf(in.rdbuf());
  auto *const old_out = std::cout.rdbuf(out.rdbuf());
  std::cin.clear();
  EffectModels::parrot();
  std::cin.clear();
  std::cin.rdbuf(old_in);
  std::cout.rdbuf(old_out);
  rest = {std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>()};
  return out.str();
}

} // namespace

int main() {
  std::string rest;
  check(parrot("one\n two \n\nthree\n", rest) == "one\n two \n" &&
            rest == "three\n",
        "lines up to an empty one");
  check(parrot("one\ntwo", rest) == "one\ntwo\n" && rest.empty(),
        "lines up to the end");
  check(parrot("", rest).empty(), "no lines");

  const auto now = [] {
    return std::chrono::duration_cast<std::chrono::milliseconds>(
               std::chrono::steady_clock::now().time_since_epoch())
        .count();
  };
  const auto start = now();
  const auto shown = EffectModels::wait_until(start + 35);
  check(shown >= start + 35 && shown <= now(), "waited until the deadline");
  check(EffectModels::wait_until(0) >= start, "nothing to wait for");

  ::unsetenv("CRANE_HOME");
  check(EffectModels::home_as("x") == "x" && !std::getenv("CRANE_HOME"),
        "a variable that was not set");
  ::setenv("CRANE_HOME", "before", 1);
  check(EffectModels::home_as("") == "" &&
            std::getenv("CRANE_HOME") == std::string("before"),
        "a variable that was");

  namespace fs = std::filesystem;
  const fs::path root =
      fs::temp_directory_path() / ("crane_effect_models_" + std::to_string(now()));
  fs::create_directory(root);
  ::setenv("TMPDIR", root.c_str(), 1);
  check(EffectModels::scratch("text"), "a file in a temporary folder");
  check(fs::is_empty(root), "nothing left of it");
  fs::remove_all(root);

  std::cout << (testStatus ? "FAIL" : "PASS") << ": effect_models\n";
  return testStatus;
}
