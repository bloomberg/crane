#include "name_clash_match_match.h"

NameClashMatchMatch::tree
NameClashMatchMatch::choose_subtree(NameClashMatchMatch::Dir d,
                                    const NameClashMatchMatch::tree &t) {
  if (std::holds_alternative<NameClashMatchMatch::tree::Leaf>(t.v())) {
    return tree::leaf();
  } else {
    const auto &[l, _, r] = std::get<NameClashMatchMatch::tree::Node>(t.v());
    switch (d) {
    case Dir::GOLEFT: {
      return *l;
    }
    case Dir::GORIGHT: {
      return *r;
    }
    default:
      std::unreachable();
    }
  }
}

uint64_t
NameClashMatchMatch::subtree_value(NameClashMatchMatch::Dir d,
                                   const NameClashMatchMatch::tree &t) {
  auto &&_sv = choose_subtree(d, t);
  if (std::holds_alternative<NameClashMatchMatch::tree::Leaf>(_sv.v())) {
    return 0;
  } else {
    const auto &[_, v, _] = std::get<NameClashMatchMatch::tree::Node>(_sv.v());
    return v;
  }
}

uint64_t
NameClashMatchMatch::inline_match_match(NameClashMatchMatch::Dir d,
                                        const NameClashMatchMatch::tree &t) {
  auto &&_sv = [&]() {
    switch (d) {
    case Dir::GOLEFT: {
      return t;
    }
    case Dir::GORIGHT: {
      return tree::leaf();
    }
    default:
      std::unreachable();
    }
  }();
  if (std::holds_alternative<NameClashMatchMatch::tree::Leaf>(_sv.v())) {
    return 100;
  } else {
    const auto &[_, v, _] = std::get<NameClashMatchMatch::tree::Node>(_sv.v());
    return v;
  }
}

uint64_t NameClashMatchMatch::double_match(const NameClashMatchMatch::tree &t) {
  uint64_t a = [&]() {
    if (std::holds_alternative<NameClashMatchMatch::tree::Leaf>(t.v())) {
      return UINT64_C(0);
    } else {
      const auto &[_, v, _] = std::get<NameClashMatchMatch::tree::Node>(t.v());
      return v;
    }
  }();
  uint64_t b = [&]() {
    if (std::holds_alternative<NameClashMatchMatch::tree::Leaf>(t.v())) {
      return UINT64_C(1);
    } else {
      const auto &[l, _, _] = std::get<NameClashMatchMatch::tree::Node>(t.v());
      auto &&_sv1 = *l;
      if (std::holds_alternative<NameClashMatchMatch::tree::Leaf>(_sv1.v())) {
        return UINT64_C(2);
      } else {
        const auto &[_, v, _] =
            std::get<NameClashMatchMatch::tree::Node>(_sv1.v());
        return v;
      }
    }
  }();
  return a + b;
}

uint64_t NameClashMatchMatch::chained(const NameClashMatchMatch::tree &t) {
  if (std::holds_alternative<NameClashMatchMatch::tree::Leaf>(t.v())) {
    return 42;
  } else {
    const auto &[_, v, _] = std::get<NameClashMatchMatch::tree::Node>(t.v());
    return v;
  }
}
