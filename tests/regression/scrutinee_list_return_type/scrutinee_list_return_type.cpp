#include "scrutinee_list_return_type.h"

List<std::pair<std::string, uint64_t>> ScrutineeListReturnType::pairs(bool) {
  List<Sum<std::string, uint64_t>> l = List<Sum<std::string, uint64_t>>::cons(
      Sum<std::string, uint64_t>::inl("b"),
      List<Sum<std::string, uint64_t>>::nil());
  if (std::holds_alternative<List<Sum<std::string, uint64_t>>::Nil>(l.v())) {
    return List<std::pair<std::string, uint64_t>>::cons(
        std::make_pair(std::string("x"), UINT64_C(1)),
        List<std::pair<std::string, uint64_t>>::nil());
  }
  return List<std::pair<std::string, uint64_t>>::nil();
}
