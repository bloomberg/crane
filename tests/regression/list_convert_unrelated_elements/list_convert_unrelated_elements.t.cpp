#include <list_convert_unrelated_elements.h>

#include <cassert>
#include <iostream>
#include <type_traits>

using M = ListConvertUnrelatedElements;

// An unconstrained converting constructor would let
//   M::count(List<M::pb>::cons(M::pb{Bool_::TRUE_, Bool_::TRUE_},
//                              List<M::pb>::nil()))
// compile and throw "unreachable: inactive constructor field".
static_assert(!std::is_convertible_v<List<M::pb>, List<M::pa>>,
              "List<pb> must not convert to List<pa>");
static_assert(!std::is_convertible_v<M::cell<M::pb>, M::cell<M::pa>>,
              "Cell<pb> must not convert to Cell<pa>");
static_assert(std::is_convertible_v<List<M::pa>, List<crane::obj>>);
static_assert(std::is_convertible_v<List<crane::obj>, List<M::pa>>);

int main() {
  List<M::pa> ok = List<M::pa>::cons(M::pa{Bool_::TRUE_}, List<M::pa>::nil());
  assert(M::count(ok) == Bool_::TRUE_);
  List<crane::obj> boxed = ok;
  List<M::pa> back = boxed;
  assert(M::count(back) == Bool_::TRUE_);
  assert(M::cell_pa(M::cell<M::pa>{M::pa{Bool_::TRUE_}}).pa_x == Bool_::TRUE_);
  std::cout << "All list_convert_unrelated_elements tests passed!"
            << std::endl;
  return 0;
}
