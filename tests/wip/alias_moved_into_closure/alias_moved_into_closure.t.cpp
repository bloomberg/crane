#include <alias_moved_into_closure.h>

#include <cassert>
#include <string>
#include <vector>

int main() {
  using M = AliasMovedIntoClosure;
  outs_seen().clear();
  assert(M::step(false, 1) == 2);
  assert((outs_seen() == std::vector<std::string>{"a", "b"}));
  outs_seen().clear();
  assert(M::step(true, 1) == 2);
  assert((outs_seen() == std::vector<std::string>{"t", "a", "b"}));
  return 0;
}
