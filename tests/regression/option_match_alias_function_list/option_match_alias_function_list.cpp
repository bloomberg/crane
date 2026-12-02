#include "option_match_alias_function_list.h"

OptionMatchAliasFunctionList::st<bool> OptionMatchAliasFunctionList::h(
    std::optional<uint64_t> a,
    const OptionMatchAliasFunctionList::st<uint64_t> &d) {
  return nth_or<crane::fn<OptionMatchAliasFunctionList::st<bool>(
      OptionMatchAliasFunctionList::st<uint64_t>)>>(
      [&]()
          -> List<crane::fn<OptionMatchAliasFunctionList::st<bool>(OptionMatchAliasFunctionList::st<uint64_t>)>> {
        if (a.has_value()) {
          return List<crane::fn<OptionMatchAliasFunctionList::st<bool>(
              OptionMatchAliasFunctionList::st<uint64_t>)>>::cons(
              [](OptionMatchAliasFunctionList::st<uint64_t>) {
                return sret<bool>(false);
              },
              List<crane::fn<OptionMatchAliasFunctionList::st<bool>(
                  OptionMatchAliasFunctionList::st<uint64_t>)>>::nil());
        }
        return List<crane::fn<OptionMatchAliasFunctionList::st<bool>(
            OptionMatchAliasFunctionList::st<uint64_t>)>>::nil();
      }(),
      0,
      [](OptionMatchAliasFunctionList::st<uint64_t>) {
        return sret<bool>(true);
      })(d);
}
