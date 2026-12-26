#include <section_mutual_fix.h>

#include <cassert>
#include <initializer_list>

template <class L>
bool holds(const L &l, std::initializer_list<unsigned> expected) {
  const L *p = &l;
  for (unsigned x : expected) {
    auto *c = std::get_if<typename L::Cons>(&p->v());
    if (!c || c->a != x)
      return false;
    p = c->l.get();
  }
  return std::holds_alternative<typename L::Nil>(p->v());
}

int main() {
  assert(holds(SectionMutualFix::leaf, {1, 2}));
  assert(holds(SectionMutualFix::node, {1, 2, 3, 4, 1, 3, 4, 2, 3, 4, 1, 2}));
  return 0;
}
