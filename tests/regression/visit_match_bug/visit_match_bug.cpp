#include "visit_match_bug.h"

VisitMatchBug::Tree VisitMatchBug::consume(VisitMatchBug::Tree t) { return t; }

uint64_t VisitMatchBug::match_after_consume(VisitMatchBug::Tree t) {
  VisitMatchBug::Tree t2 = consume(std::move(t));
  if (std::holds_alternative<VisitMatchBug::Tree::Leaf>(t2.v())) {
    const auto &[n] = std::get<VisitMatchBug::Tree::Leaf>(t2.v());
    return std::move(n);
  } else {
    const auto &[_, v, _] = std::get<VisitMatchBug::Tree::Node>(t2.v());
    return std::move(v);
  }
}

uint64_t VisitMatchBug::match_last_use(const VisitMatchBug::Tree &t) {
  if (std::holds_alternative<VisitMatchBug::Tree::Leaf>(t.v())) {
    const auto &[n] = std::get<VisitMatchBug::Tree::Leaf>(t.v());
    return n;
  } else {
    const auto &[_, v, _] = std::get<VisitMatchBug::Tree::Node>(t.v());
    return v;
  }
}

uint64_t VisitMatchBug::nested_match_consume(VisitMatchBug::Tree t) {
  return match_after_consume(std::move(t));
}

uint64_t VisitMatchBug::chain_then_match(VisitMatchBug::Tree t1) {
  VisitMatchBug::Tree t3 = consume(consume(std::move(t1)));
  if (std::holds_alternative<VisitMatchBug::Tree::Leaf>(t3.v())) {
    const auto &[n] = std::get<VisitMatchBug::Tree::Leaf>(t3.v());
    return std::move(n);
  } else {
    const auto &[_, v, _] = std::get<VisitMatchBug::Tree::Node>(t3.v());
    return std::move(v);
  }
}

uint64_t VisitMatchBug::match_extract_field(const VisitMatchBug::State &s) {
  return s.value;
}

uint64_t VisitMatchBug::match_extract_two(const VisitMatchBug::State &s) {
  uint64_t v = s.value;
  uint64_t d = s.data;
  return v + d;
}

uint64_t VisitMatchBug::match_nested(const VisitMatchBug::State &s) {
  return match_extract_field(s);
}

uint64_t VisitMatchBug::match_in_tail(const VisitMatchBug::State &s) {
  return match_extract_field(s);
}

uint64_t VisitMatchBug::match_in_expr(const VisitMatchBug::State &s) {
  return s.value + 1;
}
