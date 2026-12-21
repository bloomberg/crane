// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// Byte-level file effects.  Each check of what a file holds reads it through
// a stream of its own, while the handle under test is still open: a write
// that has returned is in the file.
#include <file_bytes.h>

#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <iterator>
#include <optional>
#include <random>
#include <string>

namespace {

using T = FileBytes;
namespace fs = std::filesystem;
using namespace std::string_literals;

int testStatus = 0;

void check(bool ok, const char *what, int line) {
  if (!ok) {
    std::cout << __FILE__ << ":" << line << ": failed: " << what << std::endl;
    if (testStatus < 100) {
      ++testStatus;
    }
  }
}

#define CHECK(X) check((X), #X, __LINE__)

std::string contents(const std::string &path) {
  std::ifstream in(path, std::ios::binary);
  return {std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>()};
}

void fill(const std::string &path, const std::string &bytes) {
  std::ofstream(path, std::ios::binary) << bytes;
}

const std::string digits = "0123456789";

void test_cursor(const std::string &p) {
  fill(p, digits);
  auto f = T::reading(p).value();
  CHECK(T::tell(f) == 0);
  CHECK(T::length_of(f) == 10);
  CHECK(T::tell(f) == 0);

  CHECK(T::next(f) == '0');
  CHECK(T::tell(f) == 1);
  CHECK(T::peek(f) == '1');
  CHECK(T::tell(f) == 1);

  CHECK(T::go_to(f, 7) && T::next(f) == '7');
  CHECK(T::go_from_end(f, 1) && T::next(f) == '9');
  CHECK(T::go_back(f, 3) && T::next(f) == '7');
  CHECK(T::go_to(f, 2) && T::go_on(f, 3) && T::next(f) == '5');

  // Before the start: refused, and the cursor stays.
  CHECK(!T::go_back(f, 7));
  CHECK(T::tell(f) == 6);
  CHECK(!T::go_from_end(f, 11));
  CHECK(T::tell(f) == 6 && T::next(f) == '6');

  // The end is not sticky: a handle that met it goes on working.
  CHECK(T::go_from_end(f, 0));
  CHECK(T::next(f) == std::nullopt);
  CHECK(T::peek(f) == std::nullopt);
  CHECK(T::tell(f) == 10 && T::length_of(f) == 10);
  CHECK(T::go_to(f, 0) && T::next(f) == '0');

  // Past the end is a position, with nothing to read.
  CHECK(T::go_to(f, 50) && T::tell(f) == 50);
  CHECK(T::next(f) == std::nullopt && T::take(f, 5).empty());
}

void test_read(const std::string &p) {
  // Every byte value, which are neither text nor signed.
  std::string all;
  for (int i = 0; i < 256; ++i) {
    all.push_back(static_cast<char>(i));
  }
  fill(p, all);
  auto f = T::reading(p).value();
  for (int i = 0; i < 256; ++i) {
    CHECK(T::next(f) == i);
  }
  CHECK(T::next(f) == std::nullopt);
  CHECK(T::next_at(f, 255) == 255);
  CHECK(T::next_at(f, 256) == std::nullopt);

  CHECK(T::go_to(f, 0));
  CHECK(T::take(f, 0).empty());
  CHECK(T::take(f, 100) == all.substr(0, 100));
  CHECK(T::take(f, 100) == all.substr(100, 100));
  CHECK(T::take(f, 100) == all.substr(200));
  CHECK(T::take(f, 100).empty());

  // A count larger than any string: what there is.
  CHECK(T::go_to(f, 0) && T::take(f, INT64_MAX) == all);

  // At a position, the cursor staying.
  CHECK(T::go_to(f, 3));
  CHECK(T::take_at(f, 250, 100) == all.substr(250));
  CHECK(T::take_at(f, 1000, 1).empty());
  CHECK(T::tell(f) == 3);
  CHECK(T::read_u16_at(f, 1) == 0x0201);
  CHECK(T::read_u16_at(f, 254) == 0xfffe);
  CHECK(T::read_u16_at(f, 255) == std::nullopt);
}

void test_lines(const std::string &p) {
  fill(p, "one\n\nthree\r\nlast");
  auto f = T::reading(p).value();
  CHECK(T::line(f) == "one");
  CHECK(T::tell(f) == 4);
  CHECK(T::line(f) == "");
  CHECK(T::line(f) == "three\r");
  CHECK(T::line(f) == "last");
  CHECK(T::line(f) == std::nullopt);
  CHECK(T::go_to(f, 0));
  const auto lines = T::lines_from(10, f);
  const auto &first = std::get<List<std::string>::Cons>(lines.v());
  CHECK(first.a == "one");
  CHECK(std::get<List<std::string>::Cons>(first.l->v()).a.empty());
}

void test_write(const std::string &p) {
  fill(p, digits);
  auto f = T::editing(p).value();

  // Overwrites, from the cursor, and nothing else.
  CHECK(T::go_to(f, 2) && T::write(f, "ab"));
  CHECK(contents(p) == "01ab456789");
  CHECK(T::tell(f) == 4);

  // Reads and writes alternate without a move between them.
  CHECK(T::next(f) == '4');
  CHECK(T::put(f, 'c'));
  CHECK(T::next(f) == '6');
  CHECK(T::take(f, 1) == "7");
  CHECK(T::write(f, "d"));
  CHECK(T::next(f) == '9');
  CHECK(contents(p) == "01ab4c67d9");

  // A byte is taken modulo 256.
  CHECK(T::put_at(f, 0, 0x1ff) && T::put_at(f, 1, 0));
  CHECK(T::tell(f) == 10);
  CHECK(T::next_at(f, 0) == 255 && T::next_at(f, 1) == 0);

  // Over the end the file grows; past it, by zeros.
  CHECK(T::go_to(f, 9) && T::write(f, "xyz"));
  CHECK(T::length_of(f) == 12);
  CHECK(T::write_at(f, 14, "!"));
  CHECK(contents(p) == "\xff\0ab4c67dxyz\0\0!"s);
  CHECK(T::write(f, "") && T::length_of(f) == 15);

  // Another handle has a cursor of its own; a copy of this one does not.
  auto other = T::reading(p).value();
  auto copy = f;
  CHECK(T::go_to(f, 5));
  CHECK(T::tell(other) == 0 && T::tell(copy) == 5);

  fill(p, digits);
  f = T::editing(p).value();
  T::replace_first(f, 'Z');
  CHECK(T::tell(f) == 1);
  CHECK(contents(p) == "Z123456789");
}

void test_modes(const std::string &p) {
  // None of those that need a file makes one.
  CHECK(!T::reading(p) && !T::editing(p));
  CHECK(!fs::exists(p));
  const std::string dir = fs::path(p).parent_path().string();
  CHECK(!T::reading(dir) && !T::editing(dir) && !T::creating(dir));
  CHECK(!T::creating(p + "/no/such"));

  // A handle for reading refuses to write, and still reads.
  fill(p, digits);
  auto r = T::reading(p).value();
  CHECK(T::next(r) == '0');
  CHECK(!T::write(r, "X"));
  CHECK(!T::put(r, 'X'));
  CHECK(!T::write_at(r, 5, "X"));
  CHECK(T::tell(r) == 1 && T::next(r) == '1');
  CHECK(!T::write(r, "X") && !T::write(r, std::string(100000, 'X')));
  CHECK(T::go_to(r, 4) && T::tell(r) == 4 && T::length_of(r) == 10);
  CHECK(!T::put(r, 'X') && T::go_on(r, 1) && T::take(r, 9) == "56789");
  CHECK(!T::put(r, 'X') && T::next(r) == std::nullopt);
  CHECK(contents(p) == digits);

  // One for appending writes at the end, wherever its cursor is.
  auto a = T::appending(p).value();
  CHECK(T::tell(a) == 0 && T::next(a) == '0');
  CHECK(T::go_to(a, 0) && T::write(a, "ab"));
  CHECK(T::write_at(a, 3, "c"));
  CHECK(T::take_at(a, 8, 9) == "89abc");
  CHECK(contents(p) == digits + "abc");
  fs::remove(p);
  CHECK(T::write(T::appending(p).value(), "new") && contents(p) == "new");

  CHECK(!T::creating_new(p) && contents(p) == "new");
  auto c = T::creating(p).value();
  CHECK(contents(p).empty());
  CHECK(T::write(c, "abc") && T::go_to(c, 1) && T::next(c) == 'b');
  fs::remove(p);
  CHECK(T::creating_new(p).has_value() && fs::exists(p));
}

void test_close(const std::string &p) {
  fill(p, digits);
  auto f = T::editing(p).value();
  auto copy = f;
  T::closing(f);
  T::closing(f);
  CHECK(T::tell(copy) == 0 && T::length_of(copy) == 0);
  CHECK(T::next(copy) == std::nullopt && T::peek(copy) == std::nullopt);
  CHECK(T::take(copy, 3).empty() && T::line(copy) == std::nullopt);
  CHECK(T::next_at(copy, 0) == std::nullopt);
  CHECK(!T::go_to(copy, 0) && !T::write(copy, "x") && !T::put_at(copy, 0, 1));
  CHECK(contents(p) == digits);
}

void test_whole_files(const std::string &p) {
  const std::string q = p + ".other";
  CHECK(T::size(p) == std::nullopt);
  CHECK(!T::resize(p, 3) && !T::copy(p, q) && !T::rename(p, q));
  fill(p, digits);
  CHECK(T::size(p) == 10);
  CHECK(T::resize(p, 4) && contents(p) == "0123");
  CHECK(T::resize(p, 6) && contents(p) == "0123\0\0"s);
  fill(q, "old, and longer");
  CHECK(T::copy(p, q) && contents(q) == contents(p));
  fill(p, "moved");
  CHECK(T::rename(p, q) && contents(q) == "moved" && !fs::exists(p));
  fs::remove(q);
}

void test_programs(const std::string &p) {
  fill(p, "HEAD\1rest");
  CHECK(T::upgrade(p) && contents(p) == "HEAD\2rest");
  CHECK(!T::upgrade(p));
  fill(p, "HEAD");
  CHECK(!T::upgrade(p) && contents(p) == "HEAD");

  // Longer than a stream's buffer, so that the edits cross its bounds.
  std::string bytes;
  std::mt19937 random(7);
  for (int i = 0; i < 10001; ++i) {
    bytes.push_back(static_cast<char>(random()));
  }
  fill(p, bytes);
  {
    auto f = T::editing(p).value();
    CHECK(T::mask_from(20000, f, 0x5a, 0) == 10001);
    std::string masked = bytes;
    for (char &c : masked) {
      c = static_cast<char>(c ^ 0x5a);
    }
    CHECK(contents(p) == masked);
    CHECK(T::go_to(f, 0) && T::mask_from(20000, f, 0x5a, 0) == 10001);
  }
  CHECK(contents(p) == bytes);

  CHECK(T::reverse_file(p, 20000));
  CHECK(contents(p) == std::string(bytes.rbegin(), bytes.rend()));
  fill(p, "ab");
  CHECK(T::reverse_file(p, 10) && contents(p) == "ba");
  fill(p, "");
  CHECK(T::reverse_file(p, 10) && contents(p).empty());
}

} // namespace

int main() {
  std::random_device random;
  const fs::path dir = fs::temp_directory_path() /
                       ("crane_file_bytes_" + std::to_string(random()) +
                        std::to_string(random()));
  fs::create_directory(dir);
  int n = 0;
  for (auto *test : {test_cursor, test_read, test_lines, test_write, test_modes,
                     test_close, test_whole_files, test_programs}) {
    test((dir / std::to_string(n++)).string());
  }
  fs::remove_all(dir);

  std::cout << (testStatus ? "FAIL" : "PASS") << ": file_bytes\n";
  return testStatus;
}
