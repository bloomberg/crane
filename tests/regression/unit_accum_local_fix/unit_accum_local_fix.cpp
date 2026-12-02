#include "unit_accum_local_fix.h"

uint64_t UnitAccumLocalFix::fill(uint64_t n) {
  std::shared_ptr<std::vector<uint64_t>> a =
      std::make_shared<std::vector<uint64_t>>(static_cast<std::size_t>(n),
                                              UINT64_C(0));
  {
    const List<uint64_t> &xs = ListDef::seq(0, n);
    const crane::fn<void(std::monostate, uint64_t)> &f =
        [=](std::monostate, uint64_t i) {
          (*a)[i] = i * 2;
          return std::monostate{};
        };
    // Tail recursion as a loop.
    const List<uint64_t> *cur_xs = &xs;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
        break;
      } else {
        const auto &[h, t] = std::get<List<uint64_t>::Cons>(cur_xs->v());
        f(std::monostate{}, h);
        cur_xs = t.get();
      }
    }
  }
  return (*a)[std::sub_sat(n, UINT64_C(1))];
}

uint64_t UnitAccumLocalFix::fill_top(uint64_t n) {
  std::shared_ptr<std::vector<uint64_t>> a =
      std::make_shared<std::vector<uint64_t>>(static_cast<std::size_t>(n),
                                              UINT64_C(0));
  each_unit(ListDef::seq(0, n), [=](std::monostate, uint64_t i) {
    (*a)[i] = i * 3;
    return std::monostate{};
  });
  return (*a)[std::sub_sat(n, UINT64_C(1))];
}

void UnitAccumLocalFix::walk_top(const List<uint64_t> &xs) {
  if (std::holds_alternative<List<uint64_t>::Nil>(xs.v())) {
    return;
  } else {
    const auto &[_, t] = std::get<List<uint64_t>::Cons>(xs.v());
    walk_top(*t);
  }
}

void UnitAccumLocalFix::walk(const List<uint64_t> &l) {
  {
    // Tail recursion as a loop.
    const List<uint64_t> *cur_xs = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
        break;
      } else {
        const auto &[_, t] = std::get<List<uint64_t>::Cons>(cur_xs->v());
        cur_xs = t.get();
      }
    }
  }
}

std::pair<std::monostate, uint64_t>
UnitAccumLocalFix::walk_pair(const List<uint64_t> &l) {
  {
    // Tail recursion as a loop.
    const List<uint64_t> *cur_xs = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
        break;
      } else {
        const auto &[_, t] = std::get<List<uint64_t>::Cons>(cur_xs->v());
        cur_xs = t.get();
      }
    }
  }
  return std::make_pair(std::monostate{}, l.length());
}

std::pair<std::monostate, std::monostate>
UnitAccumLocalFix::walk_twice(const List<uint64_t> &l) {
  auto go = [](const List<uint64_t> &xs, std::monostate) -> void {
    // Tail recursion as a loop.
    const List<uint64_t> *cur_xs = &xs;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
        return;
      } else {
        const auto &[_, t] = std::get<List<uint64_t>::Cons>(cur_xs->v());
        cur_xs = t.get();
      }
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
  // Tail recursion as a loop.
  uint64_t cur_acc = acc;
  const List<uint64_t> *cur_xs = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
      return cur_acc;
    } else {
      const auto &[x, t] = std::get<List<uint64_t>::Cons>(cur_xs->v());
      cur_acc = cur_acc + x;
      cur_xs = t.get();
    }
  }
}

List<uint64_t> ListDef::seq(uint64_t start, uint64_t len) {
  if (len == 0) {
    return List<uint64_t>::nil();
  }
  uint64_t len0 = len - 1;
  return List<uint64_t>::cons(start, seq(start + 1, len0));
}
