#include "BakeSeparateImages.h"

#include <cassert>

int main() {
  assert(BakeSeparateImages::answer == 42);
  assert(BakeSeparateImages::table.size() == 2);
  assert(BakeSeparateImages::table[0] == 21);
  assert(BakeSeparateImages::table[1] == 7);
}
