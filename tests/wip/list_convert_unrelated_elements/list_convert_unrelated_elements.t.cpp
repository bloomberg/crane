#include <list_convert_unrelated_elements.h>

#include <cassert>
#include <iostream>
#include <type_traits>

using M = ListConvertUnrelatedElements;

// Fails on the pinned Crane: List<pb> converts implicitly to List<pa>, and
// the conversion throws at runtime.  Without this line,
//   M::count(List<M::pb>::cons(M::pb{Bool_::TRUE_, Bool_::TRUE_},
//                              List<M::pb>::nil()))
// compiles and throws "unreachable: inactive constructor field".
static_assert(!std::is_convertible_v<List<M::pb>, List<M::pa>>,
              "List<pb> must not convert to List<pa>");

int main() {
  List<M::pa> ok = List<M::pa>::cons(M::pa{Bool_::TRUE_}, List<M::pa>::nil());
  assert(M::count(ok) == Bool_::TRUE_);
  std::cout << "All list_convert_unrelated_elements tests passed!"
            << std::endl;
  return 0;
}
