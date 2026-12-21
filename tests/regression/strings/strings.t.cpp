// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// The operations on strings: their answers were computed in Rocq, and are
// compared with those of the C++; and what long strings ask of the loops.
#include <strings.h>

#include <cstdint>
#include <iostream>
#include <string>

namespace {

int testStatus = 0;

void check(bool ok, const char *what) {
  if (!ok) {
    std::cerr << "failed: " << what << std::endl;
    ++testStatus;
  }
}

} // namespace

int main() {
  using T = StringsTest;
  if (const auto differs = T::differs()) {
    std::cerr << "case " << *differs << " has an answer that is not Rocq's"
              << std::endl;
    ++testStatus;
  }

  using setting = std::pair<std::string, int64_t>;
  check(T::setting(" width =  80\n") == setting("width", 80), "a setting");
  check(!T::setting("width: 80") && !T::setting("width = wide") &&
            !T::setting("width = -1") && !T::setting("width ="),
        "no settings");
  check(T::backwards(" one two\tthree ") == "three two one", "backwards");

  check(Str::to_int("9223372036854775807") == INT64_MAX, "the greatest int");
  check(!Str::to_int("9223372036854775808") &&
            !Str::to_int("99999999999999999999999") && !Str::to_int("+1"),
        "no ints");
  check(Str::to_int("000000000000000000000000000042") == 42, "zeros before");

  // Long enough that recursion, or copying what was made so far at each step,
  // would show.
  std::string many;
  for (int i = 0; i < 300000; ++i) {
    many += "Ab, ";
  }
  check(Str::replace_all(", ", ",", many).size() == 900000, "replaced");
  check(Str::join(" ", Str::words(many)).size() == 1199999, "words joined");
  check(T::count_parts(",", many) == 300001, "many parts");
  const std::string lower = Str::lower(many);
  check(lower.starts_with("ab, ab, ") && lower.size() == many.size(),
        "in lower case");
  // A string has at most 16777211 bytes.
  const std::string longest(16777211, 'a');
  check(T::join_two("b", longest, "c") == longest,
        "cut where a string of Rocq's is");

  std::cout << (testStatus ? "FAIL" : "PASS") << ": strings\n";
  return testStatus;
}
