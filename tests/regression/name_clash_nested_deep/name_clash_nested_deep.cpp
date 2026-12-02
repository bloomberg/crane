#include "name_clash_nested_deep.h"

uint64_t NameClashNestedDeep::deep4(
    const NameClashNestedDeep::mylist &a, const NameClashNestedDeep::mylist &b,
    const NameClashNestedDeep::mylist &c,
    const NameClashNestedDeep::mylist &d) {
  if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(a.v())) {
    return 0;
  } else {
    const auto &[x, _] = std::get<NameClashNestedDeep::mylist::MyCons>(a.v());
    if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(b.v())) {
      return x;
    } else {
      const auto &[y, _] = std::get<NameClashNestedDeep::mylist::MyCons>(b.v());
      if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(c.v())) {
        return x + y;
      } else {
        const auto &[z, _] =
            std::get<NameClashNestedDeep::mylist::MyCons>(c.v());
        if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(d.v())) {
          return x + y + z;
        } else {
          const auto &[w, _] =
              std::get<NameClashNestedDeep::mylist::MyCons>(d.v());
          return x + y + z + w;
        }
      }
    }
  }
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
  if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(
          combined.v_mut())) {
    return 0;
  } else {
    auto &[total, _] =
        std::get<NameClashNestedDeep::mylist::MyCons>(combined.v_mut());
    return std::move(total);
  }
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
    } else {
      const auto &[_, t] =
          std::get<NameClashNestedDeep::mylist::MyCons>(xs.v());
      return *t;
    }
  }();
  uint64_t second = [&]() {
    if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(tail.v_mut())) {
      return UINT64_C(0);
    } else {
      auto &[h, _] =
          std::get<NameClashNestedDeep::mylist::MyCons>(tail.v_mut());
      return std::move(h);
    }
  }();
  return first + second;
}

uint64_t
NameClashNestedDeep::nested_field_match(const NameClashNestedDeep::mylist &xs) {
  if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(xs.v())) {
    return 0;
  } else {
    const auto &[_, tail] =
        std::get<NameClashNestedDeep::mylist::MyCons>(xs.v());
    auto &&_sv0 = *tail;
    if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(_sv0.v())) {
      return 1;
    } else {
      const auto &[_, tail2] =
          std::get<NameClashNestedDeep::mylist::MyCons>(_sv0.v());
      auto &&_sv1 = *tail2;
      if (std::holds_alternative<NameClashNestedDeep::mylist::MyNil>(_sv1.v())) {
        return 2;
      } else {
        const auto &[v, _] =
            std::get<NameClashNestedDeep::mylist::MyCons>(_sv1.v());
        return v;
      }
    }
  }
}
