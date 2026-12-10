#include "deep_patterns.h"

uint64_t DeepPatterns::deep_option(
    std::optional<std::optional<std::optional<uint64_t>>> x) {
  if (x.has_value()) {
    const std::optional<std::optional<uint64_t>> &o = *x;
    if (o.has_value()) {
      const std::optional<uint64_t> &o0 = *o;
      if (o0.has_value()) {
        const uint64_t &n = *o0;
        return n;
      }
      return 1;
    }
    return 2;
  }
  return 3;
}

uint64_t DeepPatterns::deep_pair(
    std::pair<std::pair<uint64_t, uint64_t>, std::pair<uint64_t, uint64_t>> p) {
  const auto &[p0, p1] = p;
  const auto &[a, b] = p0;
  const auto &[c, d] = p1;
  return a + b + c + d;
}

uint64_t DeepPatterns::list_shape(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return 0;
  }
  const auto &[x, l0] = std::get<List<uint64_t>::Cons>(l.v());
  if (std::holds_alternative<List<uint64_t>::Nil>(l0->v())) {
    return x;
  }
  const auto &[y, l1] = std::get<List<uint64_t>::Cons>(l0->v());
  if (std::holds_alternative<List<uint64_t>::Nil>(l1->v())) {
    return x + y;
  }
  const auto &[z, l2] = std::get<List<uint64_t>::Cons>(l1->v());
  if (std::holds_alternative<List<uint64_t>::Nil>(l2->v())) {
    return x + y + z;
  }
  const auto &[_, rest] = std::get<List<uint64_t>::Cons>(l2->v());
  return x + y + z + rest->length();
}

uint64_t DeepPatterns::deep_sum(const DeepPatterns::outer &o) {
  if (std::holds_alternative<DeepPatterns::outer::ORight>(o.v())) {
    const auto &[n] = std::get<DeepPatterns::outer::ORight>(o.v());
    return n + 100;
  } else {
    const auto &[i] = std::get<DeepPatterns::outer::OLeft>(o.v());
    if (std::holds_alternative<DeepPatterns::inner::ILeft>(i->v())) {
      const auto &[n] = std::get<DeepPatterns::inner::ILeft>(i->v());
      return n;
    } else {
      const auto &[b] = std::get<DeepPatterns::inner::IRight>(i->v());
      if (b) {
        return 1;
      }
      return 0;
    }
  }
}

uint64_t DeepPatterns::complex_match(
    const std::optional<std::pair<uint64_t, List<uint64_t>>> &x) {
  if (x.has_value()) {
    const std::pair<uint64_t, List<uint64_t>> &p = *x;
    const auto &[n, l] = p;
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      return n;
    }
    const auto &[m, l0] = std::get<List<uint64_t>::Cons>(l.v());
    if (std::holds_alternative<List<uint64_t>::Nil>(l0->v())) {
      return n + m;
    }
    const auto &[_, rest] = std::get<List<uint64_t>::Cons>(l0->v());
    return n + m + rest->length();
  } else {
    return 0;
  }
}

uint64_t DeepPatterns::guarded_match(std::pair<uint64_t, uint64_t> p) {
  const auto &[a, b] = p;
  if (a <= b) {
    return crane::saturating_sub(b, a);
  }
  return crane::saturating_sub(a, b);
}

uint64_t DeepPatterns::match_pair_list(
    const DeepPatterns::mylist<DeepPatterns::pair<uint64_t, uint64_t>> &l) {
  if (std::holds_alternative<
          DeepPatterns::mylist<DeepPatterns::pair<uint64_t, uint64_t>>::Nil>(
          l.v())) {
    return 0;
  }
  const auto &[p, _] =
      std::get<
          DeepPatterns::mylist<DeepPatterns::pair<uint64_t, uint64_t>>::Cons>(
          l.v());
  const auto &[x, _] = p;
  return x;
}

uint64_t DeepPatterns::match_two(const DeepPatterns::mylist<uint64_t> &l) {
  if (std::holds_alternative<DeepPatterns::mylist<uint64_t>::Nil>(l.v())) {
    return 0;
  }
  const auto &[x, _] = std::get<DeepPatterns::mylist<uint64_t>::Cons>(l.v());
  return x;
}

uint64_t DeepPatterns::match_triple(const DeepPatterns::mylist<
    DeepPatterns::mylist<DeepPatterns::mylist<uint64_t>>> &l) {
  if (std::holds_alternative<DeepPatterns::mylist<
          DeepPatterns::mylist<DeepPatterns::mylist<uint64_t>>>::Nil>(l.v())) {
    return 0;
  }
  const auto &[m, _] = std::get<DeepPatterns::mylist<
      DeepPatterns::mylist<DeepPatterns::mylist<uint64_t>>>::Cons>(l.v());
  if (std::holds_alternative<
          DeepPatterns::mylist<DeepPatterns::mylist<uint64_t>>::Nil>(m.v())) {
    return 1;
  }
  const auto &[m1, _] =
      std::get<DeepPatterns::mylist<DeepPatterns::mylist<uint64_t>>::Cons>(
          m.v());
  if (std::holds_alternative<DeepPatterns::mylist<uint64_t>::Nil>(m1.v())) {
    return 2;
  }
  const auto &[n, _] = std::get<DeepPatterns::mylist<uint64_t>::Cons>(m1.v());
  return n;
}

uint64_t DeepPatterns::deep_wildcard(
    const DeepPatterns::pair<DeepPatterns::pair<uint64_t, uint64_t>,
                             DeepPatterns::pair<uint64_t, uint64_t>> &p) {
  const auto &[p0, _] = p;
  const auto &[a, _] = p0;
  return a;
}
