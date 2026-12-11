#include <loopify_const_param_vmut.h>

#include <cassert>
#include <string>

int main() {
  auto r = LoopifyConstParamVmut::refs(LoopifyConstParamVmut::t);
  int n = 0;
  const char *want[] = {"a", "b", "c"};
  for (auto p = &r; std::holds_alternative<List<std::string>::Cons>(p->v());) {
    const auto &[h, tl] = std::get<List<std::string>::Cons>(p->v());
    assert(n < 3 && h == want[n]);
    ++n;
    p = tl.get();
  }
  assert(n == 3);
  return 0;
}
