#include <nonatomic_rc_reified_tree_parameter.h>

#include <cassert>
#include <cstdint>
#include <variant>
#include <vector>

int main() {
  using M = NonatomicRcReifiedTreeParameter;
  assert(M::t == 3u);
  assert(M::t_add == 9u);
  assert(M::t_held == 20u);
  std::vector<uint64_t> scaled;
  using L = List<uint64_t>;
  for (const L *l = &M::t_scale; std::holds_alternative<L::Cons>(l->v());) {
    const auto &c = std::get<L::Cons>(l->v());
    scaled.push_back(c.a);
    l = c.l.get();
  }
  assert((scaled == std::vector<uint64_t>{0u, 7u, 14u, 21u}));
  return 0;
}
