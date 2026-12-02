#include "large_mutual.h"

uint64_t LargeMutual::expr_size(const LargeMutual::expr &e) {
  if (std::holds_alternative<LargeMutual::expr::EAdd>(e.v())) {
    const auto &[l, r] = std::get<LargeMutual::expr::EAdd>(e.v());
    return expr_size(*l) + expr_size(*r) + 1;
  } else if (std::holds_alternative<LargeMutual::expr::EMul>(e.v())) {
    const auto &[l, r] = std::get<LargeMutual::expr::EMul>(e.v());
    return expr_size(*l) + expr_size(*r) + 1;
  } else if (std::holds_alternative<LargeMutual::expr::ECond>(e.v())) {
    const auto &[b, t, f] = std::get<LargeMutual::expr::ECond>(e.v());
    return bexpr_size(*b) + expr_size(*t) + expr_size(*f) + 1;
  } else {
    return 1;
  }
}

uint64_t LargeMutual::bexpr_size(const LargeMutual::bexpr &b) {
  if (std::holds_alternative<LargeMutual::bexpr::BEq>(b.v())) {
    const auto &[l, r] = std::get<LargeMutual::bexpr::BEq>(b.v());
    return expr_size(*l) + expr_size(*r) + 1;
  } else if (std::holds_alternative<LargeMutual::bexpr::BLt>(b.v())) {
    const auto &[l, r] = std::get<LargeMutual::bexpr::BLt>(b.v());
    return expr_size(*l) + expr_size(*r) + 1;
  } else if (std::holds_alternative<LargeMutual::bexpr::BAnd>(b.v())) {
    const auto &[l, r] = std::get<LargeMutual::bexpr::BAnd>(b.v());
    return bexpr_size(*l) + bexpr_size(*r) + 1;
  } else if (std::holds_alternative<LargeMutual::bexpr::BOr>(b.v())) {
    const auto &[l, r] = std::get<LargeMutual::bexpr::BOr>(b.v());
    return bexpr_size(*l) + bexpr_size(*r) + 1;
  } else if (std::holds_alternative<LargeMutual::bexpr::BNot>(b.v())) {
    const auto &[b0] = std::get<LargeMutual::bexpr::BNot>(b.v());
    return bexpr_size(*b0) + 1;
  } else {
    return 1;
  }
}

uint64_t LargeMutual::stmt_size(const LargeMutual::stmt &s) {
  if (std::holds_alternative<LargeMutual::stmt::SAssign>(s.v())) {
    const auto &[_, e] = std::get<LargeMutual::stmt::SAssign>(s.v());
    return expr_size(*e) + 1;
  } else if (std::holds_alternative<LargeMutual::stmt::SSeq>(s.v())) {
    const auto &[s1, s2] = std::get<LargeMutual::stmt::SSeq>(s.v());
    return stmt_size(*s1) + stmt_size(*s2) + 1;
  } else if (std::holds_alternative<LargeMutual::stmt::SIf>(s.v())) {
    const auto &[b, s1, s2] = std::get<LargeMutual::stmt::SIf>(s.v());
    return bexpr_size(*b) + stmt_size(*s1) + stmt_size(*s2) + 1;
  } else if (std::holds_alternative<LargeMutual::stmt::SWhile>(s.v())) {
    const auto &[b, body] = std::get<LargeMutual::stmt::SWhile>(s.v());
    return bexpr_size(*b) + stmt_size(*body) + 1;
  } else {
    return 1;
  }
}
