// Copyright 2025 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <tree.h>

#include <functional>
#include <iostream>
#include <memory>
#include <string>
#include <variant>

// ============================================================================
//                     STANDARD BDE ASSERT TEST FUNCTION
// ----------------------------------------------------------------------------

namespace {

int testStatus = 0;

void aSsErT(bool condition, const char *message, int line) {
  if (condition) {
    std::cout << "Error " __FILE__ "(" << line << "): " << message
              << "    (failed)" << std::endl;

    if (0 <= testStatus && testStatus <= 100) {
      ++testStatus;
    }
  }
}

} // namespace

#define ASSERT(X) aSsErT(!(X), #X, __LINE__);

int main() {
  using BoolTree = Tree<Bool_>;
  const auto left = BoolTree::node(BoolTree::leaf(), Bool_::TRUE_, BoolTree::leaf());
  const auto right = BoolTree::node(BoolTree::leaf(), Bool_::FALSE_, BoolTree::leaf());
  const auto original = BoolTree::node(left, Bool_::TRUE_, right);
  const auto kept = original.edit_root(Bool_::TRUE_);
  const auto swapped = original.edit_root(Bool_::FALSE_);
  const auto& root = std::get<BoolTree::Node>(original.v());
  const auto& same = std::get<BoolTree::Node>(kept.v());
  const auto& reversed = std::get<BoolTree::Node>(swapped.v());
  ASSERT(same.t1 == root.t1 && same.t2 == root.t2 && same.x == root.x);
  ASSERT(reversed.t1 == root.t2 && reversed.t2 == root.t1 && reversed.x == root.x);
  return testStatus;
}

// clang++ -I. -std=c++23 -c tree.cpp -o tree.o
// clang++ -I. -std=c++23 -O2 tree.o tree.t.cpp -o tree.t.o; ./tree.t.o
