#include "function_alias_spelling.h"

FunctionAliasSpelling::tree FunctionAliasSpelling::g2(
    const FunctionAliasSpelling::tree &t,
    const crane::fn<
        FunctionAliasSpelling::st<int64_t>(std::pair<uint64_t, uint64_t>)> &a) {
  if (std::holds_alternative<typename FunctionAliasSpelling::tree::Leaf>(t.v())) {
    return tree::leaf();
  } else {
    const auto &[l0, v_1, _] =
        std::get<typename FunctionAliasSpelling::tree::Node>(t.v());
    const FunctionAliasSpelling::tree &l0_value = *l0;
    return g2(
        l0_value,
        [&]()
            -> crane::fn<FunctionAliasSpelling::st<int64_t>(std::pair<uint64_t, uint64_t>)> {
          if (v_1 <= 0) {
            return a;
          }
          return [](std::pair<uint64_t,
                              uint64_t>) { return sret<int64_t>(INT64_C(0)); };
        }());
  }
}

int64_t
FunctionAliasSpelling::g2z(const FunctionAliasSpelling::tree &t,
                           const crane::fn<FunctionAliasSpelling::st<int64_t>(
                               std::pair<uint64_t, uint64_t>)> &a) {
  if (std::holds_alternative<typename FunctionAliasSpelling::tree::Leaf>(t.v())) {
    return crane::apply2(a, std::make_pair(UINT64_C(0), UINT64_C(0)),
                         UINT64_C(0))
               .first;
  } else {
    const auto &[l0, v_1, _] =
        std::get<typename FunctionAliasSpelling::tree::Node>(t.v());
    const FunctionAliasSpelling::tree &l0_value = *l0;
    return g2z(
        l0_value,
        [&]()
            -> crane::fn<FunctionAliasSpelling::st<int64_t>(std::pair<uint64_t, uint64_t>)> {
          if (v_1 <= 0) {
            return a;
          }
          return [](std::pair<uint64_t,
                              uint64_t>) { return sret<int64_t>(INT64_C(0)); };
        }());
  }
}

FunctionAliasSpelling::st<bool>
FunctionAliasSpelling::sf2(FunctionAliasSpelling::st<bool> a6,
                           const List<uint64_t> &x0_) {
  crane::fn<FunctionAliasSpelling::st<bool>(std::pair<uint64_t, String>)> cf =
      [=, a6 = std::move(a6)](std::pair<uint64_t, String>) { return a6; };
  crane::fn<std::pair<uint64_t, String>(List<uint64_t>)> cg =
      [](List<uint64_t>) {
        return std::make_pair(UINT64_C(0), String::emptystring());
      };
  return cf(cg(x0_));
}
