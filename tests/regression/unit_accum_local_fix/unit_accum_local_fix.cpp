#include "unit_accum_local_fix.h"

uint64_t UnitAccumLocalFix::fill(uint64_t n) {
  std::shared_ptr<std::vector<uint64_t>> a =
      std::make_shared<std::vector<uint64_t>>(n, 0);
  {
    const List<uint64_t> &xs = ListDef::seq(0, n);
    const crane::fn<void(std::monostate, uint64_t)> &f =
        [=](std::monostate, uint64_t i) {
          (*a)[i] = i * 2;
          return std::monostate{};
        };
    const List<uint64_t> *cur_xs = &xs;
    while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_xs->v())) {
      const auto &[h, t] = *c;
      f(std::monostate{}, h);
      cur_xs = t.get();
    }
  }
  return (*a)[crane::saturating_sub(n, UINT64_C(1))];
}

uint64_t UnitAccumLocalFix::fill_top(uint64_t n) {
  std::shared_ptr<std::vector<uint64_t>> a =
      std::make_shared<std::vector<uint64_t>>(n, 0);
  each_unit(ListDef::seq(0, n), [=](std::monostate, uint64_t i) {
    (*a)[i] = i * 3;
    return std::monostate{};
  });
  return (*a)[crane::saturating_sub(n, UINT64_C(1))];
}

void UnitAccumLocalFix::walk_top(const List<uint64_t> &xs) {
  if (std::holds_alternative<List<uint64_t>::Nil>(xs.v())) {
    return;
  }
  const auto &[_, t] = std::get<List<uint64_t>::Cons>(xs.v());
  walk_top(*t);
}

void UnitAccumLocalFix::walk(const List<uint64_t> &l) {
  {
    const List<uint64_t> *cur_xs = &l;
    while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_xs->v())) {
      const auto &[_, t] = *c;
      cur_xs = t.get();
    }
  }
}

std::pair<std::monostate, uint64_t>
UnitAccumLocalFix::walk_pair(const List<uint64_t> &l) {
  {
    const List<uint64_t> *cur_xs = &l;
    while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_xs->v())) {
      const auto &[_, t] = *c;
      cur_xs = t.get();
    }
  }
  return std::make_pair(std::monostate{}, l.length());
}

std::pair<std::monostate, std::monostate>
UnitAccumLocalFix::walk_twice(const List<uint64_t> &l) {
  auto go = [&](const List<uint64_t> &xs, std::monostate) -> void {
    const List<uint64_t> *cur_xs = &xs;
    while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_xs->v())) {
      const auto &[_, t] = *c;
      cur_xs = t.get();
    }
    return;
  };
  return std::make_pair(
      [&]() {
        go(l, std::monostate{});
        return std::monostate{};
      }(),
      [&]() {
        go(l.rev(), std::monostate{});
        return std::monostate{};
      }());
}

uint64_t UnitAccumLocalFix::sum_with_unit(const List<uint64_t> &l) {
  uint64_t acc = 0;
  uint64_t cur_acc = acc;
  const List<uint64_t> *cur_xs = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_xs->v())) {
    const auto &[x, t] = *c;
    cur_acc = cur_acc + x;
    cur_xs = t.get();
  }
  return cur_acc;
}

List<uint64_t> ListDef::seq(uint64_t start, uint64_t len) {
  if (len == 0) {
    return List<uint64_t>::nil();
  }
  uint64_t len0 = len - 1;
  return List<uint64_t>::cons(start, seq(start + 1, len0));
}
