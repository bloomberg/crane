#include "name_clash_nested_deep.h"

uint64_t NameClashNestedDeep::deep4(
    const NameClashNestedDeep::mylist &a, const NameClashNestedDeep::mylist &b,
    const NameClashNestedDeep::mylist &c,
    const NameClashNestedDeep::mylist &d) {
  if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(a.v())) {
    return 0;
  }
  const auto &[x, _] = std::get<NameClashNestedDeep::mylist::MyCons>(a.v());
  if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(b.v())) {
    return x;
  }
  const auto &[y, _] = std::get<NameClashNestedDeep::mylist::MyCons>(b.v());
  if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(c.v())) {
    return x + y;
  }
  const auto &[z, _] = std::get<NameClashNestedDeep::mylist::MyCons>(c.v());
  if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(d.v())) {
    return x + y + z;
  }
  const auto &[w, _] = std::get<NameClashNestedDeep::mylist::MyCons>(d.v());
  return x + y + z + w;
}

uint64_t
NameClashNestedDeep::let_match_chain(const NameClashNestedDeep::mylist &xs,
                                     const NameClashNestedDeep::mylist &ys) {
  uint64_t hd_x = [&]() {
    if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(xs.v())) {
      return UINT64_C(0);
    } else {
      const auto &[h, _] =
          std::get<NameClashNestedDeep::mylist::MyCons>(xs.v());
      return h;
    }
  }();
  uint64_t hd_y = [&]() {
    if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(ys.v())) {
      return UINT64_C(0);
    } else {
      const auto &[h, _] =
          std::get<NameClashNestedDeep::mylist::MyCons>(ys.v());
      return h;
    }
  }();
  NameClashNestedDeep::mylist combined =
      mylist::mycons(hd_x + hd_y, mylist::mynil());
  if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(combined.v())) {
    return 0;
  }
  const auto &[total, _] =
      std::get<NameClashNestedDeep::mylist::MyCons>(combined.v());
  return std::move(total);
}

uint64_t
NameClashNestedDeep::multi_match_same(const NameClashNestedDeep::mylist &xs) {
  uint64_t first = [&]() {
    if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(xs.v())) {
      return UINT64_C(0);
    } else {
      const auto &[h, _] =
          std::get<NameClashNestedDeep::mylist::MyCons>(xs.v());
      return h;
    }
  }();
  NameClashNestedDeep::mylist tail = [&]() {
    if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(xs.v())) {
      return mylist::mynil();
    }
    const auto &[_, t] = std::get<NameClashNestedDeep::mylist::MyCons>(xs.v());
    return *t;
  }();
  uint64_t second = [&]() {
    if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(tail.v())) {
      return UINT64_C(0);
    } else {
      const auto &[h, _] =
          std::get<NameClashNestedDeep::mylist::MyCons>(tail.v());
      return std::move(h);
    }
  }();
  return first + second;
}

uint64_t
NameClashNestedDeep::nested_field_match(const NameClashNestedDeep::mylist &xs) {
  if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(xs.v())) {
    return 0;
  }
  const auto &[_, tail] = std::get<NameClashNestedDeep::mylist::MyCons>(xs.v());
  if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(tail->v())) {
    return 1;
  }
  const auto &[_, tail2] =
      std::get<NameClashNestedDeep::mylist::MyCons>(tail->v());
  if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(tail2->v())) {
    return 2;
  }
  const auto &[v, _] =
      std::get<NameClashNestedDeep::mylist::MyCons>(tail2->v());
  return v;
}
