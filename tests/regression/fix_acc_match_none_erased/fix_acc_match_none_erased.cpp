#include "fix_acc_match_none_erased.h"

std::pair<std::optional<std::string>, uint64_t>
FixAccMatchNoneErased::run(const List<uint64_t> &n) {
  List<std::string> l = List<std::string>::cons("", List<std::string>::nil());
  std::pair<std::optional<std::string>, uint64_t> acc =
      std::holds_alternative<List<uint64_t>::Nil>(n.v())
          ? std::make_pair(std::optional<std::string>(), UINT64_C(2))
          : std::make_pair(std::optional<std::string>(), UINT64_C(3));
  if (std::holds_alternative<List<std::string>::Nil>(l.v())) {
    return acc;
  }
  return std::make_pair(std::optional<std::string>(), UINT64_C(1));
}
