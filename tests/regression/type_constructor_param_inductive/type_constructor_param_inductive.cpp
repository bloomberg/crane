#include "type_constructor_param_inductive.h"

uint64_t TypeConstructorParamInductive::size_list(
    const TypeConstructorParamInductive::wrapped<List<crane::obj>,
                                                 uint64_t> &w) {
  if (std::holds_alternative<TypeConstructorParamInductive::wrapped<
          List<crane::obj>, uint64_t>::Wrap>(w.v())) {
    const auto &[l] = std::get<TypeConstructorParamInductive::wrapped<
        List<crane::obj>, uint64_t>::Wrap>(w.v());
    return l.length();
  } else {
    const auto &[a, b] = std::get<TypeConstructorParamInductive::wrapped<
        List<crane::obj>, uint64_t>::Pair2>(w.v());
    return a.length() + b.length();
  }
}

uint64_t TypeConstructorParamInductive::size_opt(
    const TypeConstructorParamInductive::wrapped<std::optional<crane::obj>,
                                                 uint64_t> &w) {
  if (std::holds_alternative<TypeConstructorParamInductive::wrapped<
          std::optional<crane::obj>, uint64_t>::Wrap>(w.v())) {
    const auto &[o] = std::get<TypeConstructorParamInductive::wrapped<
        std::optional<crane::obj>, uint64_t>::Wrap>(w.v());
    if (o.has_value()) {
      return 1;
    }
    return 0;
  } else {
    const auto &[a, b] = std::get<TypeConstructorParamInductive::wrapped<
        std::optional<crane::obj>, uint64_t>::Pair2>(w.v());
    return [&]() -> uint64_t {
      if (a.has_value()) {
        return 1;
      }
      return 0;
    }() + [&]() -> uint64_t {
      if (b.has_value()) {
        return 1;
      }
      return 0;
    }();
  }
}
