// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include "mapping_statements.h"

#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <variant>

using M = MappingStatements;

template <typename F> bool throws_out_of_range(F f) {
  try {
    f();
  } catch (const std::out_of_range &) {
    return true;
  }
  return false;
}

template <typename L> std::size_t length(const L &l) {
  std::size_t n = 0;
  const L *p = &l;
  while (const auto *c = std::get_if<typename L::Cons>(&p->v())) {
    ++n;
    p = &*c->l;
  }
  return n;
}

int main() {
  // pick c x y is x + y + x, or x + y.
  assert(M::declared(true, 2, 3) == 14);
  assert(M::declared(false, 2, 3) == 10);
  assert(M::returned(true, 2, 3) == 7);
  assert(M::returned(false, 2, 3) == 5);
  assert(M::nested(true, 2, 3) == (3 + 6 + 3) + 1 + 2);
  assert(M::nested(false, 2, 3) == (3 + 6) + 1 + 2);
  assert(throws_out_of_range([] { M::nested(true, 101, 3); }));
  assert(M::twice(4) == 20);
  assert(throws_out_of_range([] { M::twice(100); }));
  assert(M::in_match(0) == 14);
  assert(M::in_match(3) == 12);

  const std::filesystem::path dir =
      std::filesystem::temp_directory_path() /
      ("crane_mapping_statements_" + std::to_string(std::rand()));
  std::filesystem::remove_all(dir);
  std::filesystem::create_directories(dir);
  const std::string base = dir.string() + "/";

  // The files written are closed when the next statement reads them.
  assert(M::round_trip(base, "file") == "one two");
  assert(!std::filesystem::exists(base + "file"));

  M::event_write(base + "a");
  assert(M::event_exists(base + "a"));
  assert(!M::event_exists(base + "b"));
  assert(M::viewed("") == "empty");
  assert(M::viewed(base + "a") == base + "a");

  {
    std::ostringstream out, err;
    auto *cout = std::cout.rdbuf(out.rdbuf());
    auto *cerr = std::cerr.rdbuf(err.rdbuf());
    M::event_write(base + "ax");
    M::echo(base + "a");
    M::echo(base + "none");
    std::cout.rdbuf(cout);
    std::cerr.rdbuf(cerr);
    assert(out.str() == base + "ax\n\n");
    assert(err.str() == "Failed to open file " + base + "none\n" +
                            "Failed to open file " + base + "nonex\n");
  }
  M::twice_viewed(base + "a");
  assert(M::viewed(base + "a") == base + "a");

  // Listed while its subdirectory is there; the subdirectory is then gone.
  assert(length(M::listed(dir.string())) == 3);
  assert(!std::filesystem::exists(base + "sub"));
  assert(length(M::listed(base + "a")) == 0);

  assert(M::resolve(dir.string()) == std::filesystem::canonical(dir).string());
  assert(M::resolve(base + "none") == "none");

  ::setenv("CRANE_MAPPING_STATEMENTS", "set", 1);
  assert(M::find_env("CRANE_MAPPING_STATEMENTS") == std::string("set"));
  assert(M::event_env("CRANE_MAPPING_STATEMENTS") == std::string("set"));
  ::unsetenv("CRANE_MAPPING_STATEMENTS");
  assert(!M::find_env("CRANE_MAPPING_STATEMENTS"));

  std::filesystem::remove_all(dir);
  std::cout << "All mapping_statements tests passed!\n";
  return 0;
}
