// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// Operations that fail, and say so: each is made to, and told apart from one
// that has nothing to answer with.
#include <failures.h>

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <unistd.h>

namespace {

int testStatus = 0;

void check(bool ok, const char *what) {
  if (!ok) {
    std::cerr << "failed: " << what << std::endl;
    ++testStatus;
  }
}

template <typename F>
std::string printed(const std::string &input, F f) {
  std::istringstream in(input);
  std::ostringstream out;
  auto *const old_in = std::cin.rdbuf(in.rdbuf());
  auto *const old_out = std::cout.rdbuf(out.rdbuf());
  std::cin.clear();
  f();
  std::cin.clear();
  std::cin.rdbuf(old_in);
  std::cout.rdbuf(old_out);
  return out.str();
}

} // namespace

int main() {
  namespace fs = std::filesystem;
  using T = FailuresTest;

  const auto copied = [](const std::string &input) {
    return printed(input, [] { T::copy_lines(); });
  };
  check(copied("one\n\n\ntwo\n") == "one\n\n\ntwo\n", "empty lines are lines");
  check(copied("one\ntwo") == "one\ntwo\n", "a last line with no newline");
  check(copied("\n") == "\n", "one empty line");
  check(copied("").empty(), "no line");

  std::random_device random;
  const fs::path before = fs::current_path();
  const fs::path root =
      fs::temp_directory_path() / ("crane_failures_" + std::to_string(random()) +
                                   std::to_string(random()));
  fs::create_directory(root);
  const auto at = [&](const char *name) { return (root / name).string(); };

  check(T::write_it(at("empty"), ""), "an empty file written");
  check(T::read_it(at("empty")) == "", "an empty file");
  check(!T::read_it(at("missing")), "no file");
  check(!T::read_it(root.string()), "a folder is not read");
  check(!T::write_it(root.string(), "x"), "nor written");
  check(!T::write_it(at("missing/file"), "x"), "a file in no folder");
  check(!T::append_it(at("missing/file"), "x"), "nor appended to");
  check(T::append_it(at("file"), std::string("a\0b", 3)) &&
            T::append_it(at("file"), "\r\n"),
        "appended");
  check(T::read_it(at("file")) == std::string("a\0b\r\n", 5), "every byte");
  check(T::save(at("file"), "new") && !T::save(at("missing/file"), "new"),
        "saved, or not");

  // As long as a string may be, and longer.
  const std::string longest(16777211, 'x');
  check(T::write_it(at("long"), longest), "a long file written");
  check(T::read_it(at("long")) == longest, "a long file");
  check(T::length_of(at("long")) == 16777211, "its length");
  check(T::append_it(at("long"), "x"), "a byte more");
  check(!T::read_it(at("long")), "too long for a string");

  if (::geteuid() != 0) {
    std::ofstream(at("closed")) << "secret";
    fs::permissions(at("closed"), fs::perms::none);
    check(!T::read_it(at("closed")), "not allowed to read");
    check(!T::write_it(at("closed"), "x"), "nor to write");
  }
  if (fs::exists("/dev/full")) {
    check(!T::write_it("/dev/full", "x"), "a full disk");
  }

  check(printed("", [&] { check(!T::show(at("missing")), "not shown"); }) ==
            "cannot read it\n",
        "said that it cannot be read");
  check(printed("", [&] { check(T::show(at("file")), "shown"); }) == "new",
        "the file shown");
  T::careless(at("careless"));
  check(!fs::exists(at("careless")), "nothing left");

  check(!T::remove_it(at("missing")), "nothing to remove");
  fs::create_directories(at("full/inner"));
  check(!T::remove_it(at("full")), "a folder with something in it");
  check(T::remove_it(at("full/inner")) && T::how_many(at("full")) == 0,
        "an empty folder");
  check(!T::how_many(at("missing")) && !T::how_many(at("file")),
        "not folders");
  check(T::how_many(root.string()) >= 4, "a folder's names");

  check(!T::find_it(at("missing")) &&
            T::find_it(at("full")) == fs::canonical(at("full")).string(),
        "a path that is there, or not");
  fs::current_path(root);
  check(T::here() == fs::canonical(root).string(), "the current folder");
  check(T::from_here(at("full/x")) == "full/x", "a relative path");
  check(T::from_root("x") == (fs::current_path() / "x").string(),
        "an absolute path");
  fs::create_directory("gone");
  fs::current_path("gone");
  fs::remove(root / "gone");
  check(!T::here(), "the current folder is gone");
  fs::current_path(before);

  check(T::set_it("CRANE_FAILURES", "1") &&
            std::getenv("CRANE_FAILURES") == std::string("1"),
        "a variable set");
  check(T::unset_it("CRANE_FAILURES") && !std::getenv("CRANE_FAILURES"),
        "and unset");
  check(!T::set_it("", "1") && !T::set_it("a=b", "1") && !T::unset_it("a=b"),
        "no such variables");

  ::setenv("TMPDIR", at("missing").c_str(), 1);
  check(!T::new_file("a") && !T::new_folder("a"), "no folder for them");
  ::setenv("TMPDIR", root.c_str(), 1);
  const auto file = T::new_file("a/../note");
  const auto folder = T::new_folder("/");
  check(file && fs::is_regular_file(*file) && fs::is_empty(*file) &&
            fs::path(*file).filename() == "note" &&
            fs::path(*file).parent_path().parent_path() == root,
        "a temporary file");
  check(folder && fs::is_directory(*folder) &&
            fs::path(*folder).parent_path() == root &&
            fs::path(*folder).filename().string().starts_with("tmp"),
        "a temporary folder");

  fs::remove_all(root);
  std::cout << (testStatus ? "FAIL" : "PASS") << ": failures\n";
  return testStatus;
}
