#include "name_clash_scope_leak.h"

List<uint64_t> NameClashScopeLeak::rotate(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return List<uint64_t>::nil();
  } else {
    const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
    return rest->app(List<uint64_t>::cons(x, List<uint64_t>::nil()));
  }
}

uint64_t NameClashScopeLeak::heads_sum(const List<uint64_t> &l1,
                                       const List<uint64_t> &l2) {
  uint64_t h1 = [&]() {
    if (std::holds_alternative<List<uint64_t>::Nil>(l1.v())) {
      return UINT64_C(0);
    } else {
      const auto &[x, _] = std::get<List<uint64_t>::Cons>(l1.v());
      return x;
    }
  }();
  uint64_t h2 = [&]() {
    if (std::holds_alternative<List<uint64_t>::Nil>(l2.v())) {
      return UINT64_C(0);
    } else {
      const auto &[x, _] = std::get<List<uint64_t>::Cons>(l2.v());
      return x;
    }
  }();
  return h1 + h2;
}

uint64_t NameClashScopeLeak::first_two_sum(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
    auto &&_sv0 = *rest;
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
      return x;
    } else {
      const auto &[y, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
      return x + y;
    }
  }
}

uint64_t NameClashScopeLeak::branch_let_clash(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[x, _] = std::get<List<uint64_t>::Cons>(l.v());
    return x * 2;
  }
}

uint64_t NameClashScopeLeak::triple_head(const List<uint64_t> &l1,
                                         const List<uint64_t> &l2,
                                         const List<uint64_t> &l3) {
  uint64_t a = [&]() {
    if (std::holds_alternative<List<uint64_t>::Nil>(l1.v())) {
      return UINT64_C(0);
    } else {
      const auto &[x, _] = std::get<List<uint64_t>::Cons>(l1.v());
      return x;
    }
  }();
  uint64_t b = [&]() {
    if (std::holds_alternative<List<uint64_t>::Nil>(l2.v())) {
      return UINT64_C(0);
    } else {
      const auto &[x, _] = std::get<List<uint64_t>::Cons>(l2.v());
      return x;
    }
  }();
  uint64_t c = [&]() {
    if (std::holds_alternative<List<uint64_t>::Nil>(l3.v())) {
      return UINT64_C(0);
    } else {
      const auto &[x, _] = std::get<List<uint64_t>::Cons>(l3.v());
      return x;
    }
  }();
  return a + b + c;
}

uint64_t NameClashScopeLeak::pair_match(
    const std::pair<List<uint64_t>, List<uint64_t>> &p) {
  const auto &[l1, l2] = p;
  uint64_t h1 = [&]() {
    if (std::holds_alternative<List<uint64_t>::Nil>(l1.v())) {
      return UINT64_C(0);
    } else {
      const auto &[x, _] = std::get<List<uint64_t>::Cons>(l1.v());
      return x;
    }
  }();
  uint64_t h2 = [&]() {
    if (std::holds_alternative<List<uint64_t>::Nil>(l2.v())) {
      return UINT64_C(0);
    } else {
      const auto &[x, _] = std::get<List<uint64_t>::Cons>(l2.v());
      return x;
    }
  }();
  return h1 + h2;
}
