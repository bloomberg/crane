#include <match_app_string_typed_fit.h>

#include <cassert>

int main() {
  using M = MatchAppStringTypedFit;
  auto r = M::t;
  const auto *c = std::get_if<List<uint64_t>::Cons>(&r.v());
  assert(c && c->a == 8u);
  assert(std::holds_alternative<List<uint64_t>::Nil>(c->l->v()));
  return 0;
}
