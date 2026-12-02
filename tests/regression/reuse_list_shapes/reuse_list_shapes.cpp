#include "reuse_list_shapes.h"

Positive Pos::pred_double(Positive x) {
  // Reuse the matched cell in place when this is its only owner; otherwise
  // rebuild.
  if (x.v().index() == 0) {
    if (crane::get<Positive::XI>(x.v_mut()).a0.use_count() == 1) {
      Positive p = std::move(*crane::get<Positive::XI>(x.v_mut()).a0);
      return Positive::xi_crane_reuse(
          std::move(crane::get<Positive::XI>(x.v_mut()).a0),
          Positive::xo(std::move(p)));
    }
    if (crane::holds_alternative<Positive::XI>(x.v_mut())) {
      auto &[p] = crane::get<Positive::XI>(x.v_mut());
      return Positive::xi(Positive::xo(crane::child(p)));
    } else if (crane::holds_alternative<Positive::XO>(x.v_mut())) {
      auto &[p] = crane::get<Positive::XO>(x.v_mut());
      return Positive::xi(pred_double(*p));
    } else {
      return Positive::xh();
    }
  } else {
    if (crane::holds_alternative<Positive::XI>(x.v_mut())) {
      auto &[p] = crane::get<Positive::XI>(x.v_mut());
      return Positive::xi(Positive::xo(crane::child(p)));
    } else if (crane::holds_alternative<Positive::XO>(x.v_mut())) {
      auto &[p] = crane::get<Positive::XO>(x.v_mut());
      return Positive::xi(pred_double(*p));
    } else {
      return Positive::xh();
    }
  }
}

Pos::mask Pos::succ_double_mask(Pos::mask x) {
  if (crane::holds_alternative<Pos::mask::IsNul>(x.v_mut())) {
    return mask::ispos(Positive::xh());
  } else if (crane::holds_alternative<Pos::mask::IsPos>(x.v_mut())) {
    auto &[p] = crane::get<Pos::mask::IsPos>(x.v_mut());
    return mask::ispos(Positive::xi(crane::child(p)));
  } else {
    return mask::isneg();
  }
}

Pos::mask Pos::double_mask(Pos::mask x) {
  if (crane::holds_alternative<Pos::mask::IsNul>(x.v_mut())) {
    return mask::isnul();
  } else if (crane::holds_alternative<Pos::mask::IsPos>(x.v_mut())) {
    auto &[p] = crane::get<Pos::mask::IsPos>(x.v_mut());
    return mask::ispos(Positive::xo(crane::child(p)));
  } else {
    return mask::isneg();
  }
}

Pos::mask Pos::double_pred_mask(const Positive &x) {
  if (crane::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = crane::get<Positive::XI>(x.v());
    return mask::ispos(Positive::xo(Positive::xo(crane::child(p))));
  } else if (crane::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = crane::get<Positive::XO>(x.v());
    return mask::ispos(Positive::xo(pred_double(*p)));
  } else {
    return mask::isnul();
  }
}

Pos::mask Pos::sub_mask(const Positive &x, const Positive &y) {
  if (crane::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = crane::get<Positive::XI>(x.v());
    if (crane::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = crane::get<Positive::XI>(y.v());
      return double_mask(sub_mask(*p, *q));
    } else if (crane::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = crane::get<Positive::XO>(y.v());
      return succ_double_mask(sub_mask(*p, *q));
    } else {
      return mask::ispos(Positive::xo(crane::child(p)));
    }
  } else if (crane::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = crane::get<Positive::XO>(x.v());
    if (crane::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = crane::get<Positive::XI>(y.v());
      return succ_double_mask(sub_mask_carry(*p, *q));
    } else if (crane::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = crane::get<Positive::XO>(y.v());
      return double_mask(sub_mask(*p, *q));
    } else {
      return mask::ispos(pred_double(*p));
    }
  } else {
    if (crane::holds_alternative<Positive::XH>(y.v())) {
      return mask::isnul();
    } else {
      return mask::isneg();
    }
  }
}

Pos::mask Pos::sub_mask_carry(const Positive &x, const Positive &y) {
  if (crane::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = crane::get<Positive::XI>(x.v());
    if (crane::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = crane::get<Positive::XI>(y.v());
      return succ_double_mask(sub_mask_carry(*p, *q));
    } else if (crane::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = crane::get<Positive::XO>(y.v());
      return double_mask(sub_mask(*p, *q));
    } else {
      return mask::ispos(pred_double(*p));
    }
  } else if (crane::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = crane::get<Positive::XO>(x.v());
    if (crane::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = crane::get<Positive::XI>(y.v());
      return double_mask(sub_mask_carry(*p, *q));
    } else if (crane::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = crane::get<Positive::XO>(y.v());
      return succ_double_mask(sub_mask_carry(*p, *q));
    } else {
      return double_pred_mask(*p);
    }
  } else {
    return mask::isneg();
  }
}

Comparison Pos::compare_cont(Comparison r, const Positive &x,
                             const Positive &y) {
  if (crane::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = crane::get<Positive::XI>(x.v());
    if (crane::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = crane::get<Positive::XI>(y.v());
      return compare_cont(r, *p, *q);
    } else if (crane::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = crane::get<Positive::XO>(y.v());
      return compare_cont(Comparison::GT, *p, *q);
    } else {
      return Comparison::GT;
    }
  } else if (crane::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = crane::get<Positive::XO>(x.v());
    if (crane::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = crane::get<Positive::XI>(y.v());
      return compare_cont(Comparison::LT, *p, *q);
    } else if (crane::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = crane::get<Positive::XO>(y.v());
      return compare_cont(r, *p, *q);
    } else {
      return Comparison::GT;
    }
  } else {
    if (crane::holds_alternative<Positive::XH>(y.v())) {
      return r;
    } else {
      return Comparison::LT;
    }
  }
}

Comparison Pos::compare(const Positive &x, const Positive &y) {
  return compare_cont(Comparison::EQ, x, y);
}

uint64_t Pos::to_nat(const Positive &x) {
  return iter_op<uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      x,
      UINT64_C(1));
}

N BinNat::succ_double(N x) {
  if (crane::holds_alternative<N::N0>(x.v_mut())) {
    return N::npos(Positive::xh());
  } else {
    auto &[p] = crane::get<N::Npos>(x.v_mut());
    return N::npos(Positive::xi(crane::child(p)));
  }
}

N BinNat::double_(N n) {
  if (crane::holds_alternative<N::N0>(n.v_mut())) {
    return N::n0();
  } else {
    auto &[p] = crane::get<N::Npos>(n.v_mut());
    return N::npos(Positive::xo(crane::child(p)));
  }
}

N BinNat::sub(N n, N m) {
  if (crane::holds_alternative<N::N0>(n.v())) {
    return N::n0();
  } else {
    const auto &[n_] = crane::get<N::Npos>(n.v());
    if (crane::holds_alternative<N::N0>(m.v_mut())) {
      return n;
    } else {
      auto &[m_] = crane::get<N::Npos>(m.v_mut());
      auto &&_sv1 = Pos::sub_mask(*n_, *m_);
      if (crane::holds_alternative<Pos::mask::IsPos>(_sv1.v())) {
        const auto &[p] = crane::get<Pos::mask::IsPos>(_sv1.v());
        return N::npos(*p);
      } else {
        return N::n0();
      }
    }
  }
}

Comparison BinNat::compare(const N &n, const N &m) {
  if (crane::holds_alternative<N::N0>(n.v())) {
    if (crane::holds_alternative<N::N0>(m.v())) {
      return Comparison::EQ;
    } else {
      return Comparison::LT;
    }
  } else {
    const auto &[n_] = crane::get<N::Npos>(n.v());
    if (crane::holds_alternative<N::N0>(m.v())) {
      return Comparison::GT;
    } else {
      const auto &[m_] = crane::get<N::Npos>(m.v());
      return Pos::compare(*n_, *m_);
    }
  }
}

bool BinNat::leb(const N &x, const N &y) {
  switch (compare(x, y)) {
  case Comparison::GT: {
    return false;
  }
  default: {
    return true;
  }
  }
}

std::pair<N, N> BinNat::pos_div_eucl(const Positive &a, N b) {
  if (crane::holds_alternative<Positive::XI>(a.v())) {
    const auto &[a_] = crane::get<Positive::XI>(a.v());
    auto [q, r] = pos_div_eucl(*a_, b);
    N r_ = succ_double(std::move(r));
    return leb(b, r_) ? std::make_pair(succ_double(std::move(q)),
                                       sub(std::move(r_), std::move(b)))
                      : std::make_pair(double_(std::move(q)), std::move(r_));
  } else if (crane::holds_alternative<Positive::XO>(a.v())) {
    const auto &[a_] = crane::get<Positive::XO>(a.v());
    auto [q, r] = pos_div_eucl(*a_, b);
    N r_ = double_(std::move(r));
    return leb(b, r_) ? std::make_pair(succ_double(std::move(q)),
                                       sub(std::move(r_), std::move(b)))
                      : std::make_pair(double_(std::move(q)), std::move(r_));
  } else {
    if (crane::holds_alternative<N::N0>(b.v_mut())) {
      return std::make_pair(N::n0(), N::npos(Positive::xh()));
    } else {
      auto &[p] = crane::get<N::Npos>(b.v_mut());
      auto &&_sv = *p;
      if (crane::holds_alternative<Positive::XH>(_sv.v())) {
        return std::make_pair(N::npos(Positive::xh()), N::n0());
      } else {
        return std::make_pair(N::n0(), N::npos(Positive::xh()));
      }
    }
  }
}

std::pair<N, N> BinNat::div_eucl(const N &a, N b) {
  if (crane::holds_alternative<N::N0>(a.v())) {
    return std::make_pair(N::n0(), N::n0());
  } else {
    const auto &[na] = crane::get<N::Npos>(a.v());
    if (crane::holds_alternative<N::N0>(b.v())) {
      return std::make_pair(N::n0(), a);
    } else {
      return pos_div_eucl(*na, b);
    }
  }
}

N BinNat::div(const N &a, N b) { return div_eucl(a, std::move(b)).first; }

uint64_t BinNat::to_nat(const N &a) {
  if (crane::holds_alternative<N::N0>(a.v())) {
    return 0;
  } else {
    const auto &[p] = crane::get<N::Npos>(a.v());
    return Pos::to_nat(*p);
  }
}

List<uint64_t> ReuseListShapes::bump(List<uint64_t> l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills. The input's cells are reused in place while uniquely owned.
  crane::rc<List<uint64_t>> _head{};
  crane::rc<List<uint64_t>> *_write = &_head;
  crane::rc<List<uint64_t>> _own = crane::rc<List<uint64_t>>();
  bool _uniq = true;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (crane::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      *_write = crane::make_rc<List<uint64_t>>(List<uint64_t>::nil());
      break;
    } else {
      const auto &[x, t] = crane::get<List<uint64_t>::Cons>(cur_l->v());
      auto _rs = crane::reuse_step(_own, _uniq, t);
      *_write = crane::make_rc_reusing_unchecked(
          std::move(_rs.token),
          List<uint64_t>::Cons(crane::unbox(x) + 1, nullptr));
      _write = &crane::get<List<uint64_t>::Cons>((*_write)->v_mut()).l;
      _own = std::move(_rs.next);
      cur_l = _own.get();
      continue;
    }
  }
  return std::move(*_head);
}

List<uint64_t> ReuseListShapes::take(uint64_t n, List<uint64_t> l) {
  // Reuse the matched cell in place when this is its only owner; otherwise
  // rebuild.
  if (l.v().index() == 1) {
    if (crane::get<List<uint64_t>::Cons>(l.v_mut()).l.use_count() == 1) {
      uint64_t x = crane::unbox(crane::get<List<uint64_t>::Cons>(l.v_mut()).a);
      List<uint64_t> t =
          std::move(*crane::get<List<uint64_t>::Cons>(l.v_mut()).l);
      if (n == 0) {
        return List<uint64_t>::nil();
      } else {
        uint64_t m = n - 1;
        return List<uint64_t>::cons_crane_reuse(
            std::move(crane::get<List<uint64_t>::Cons>(l.v_mut()).l), x,
            take(m, std::move(t)));
      }
    }
    if (crane::holds_alternative<List<uint64_t>::Nil>(l.v_mut())) {
      return List<uint64_t>::nil();
    } else {
      auto &[x, t] = crane::get<List<uint64_t>::Cons>(l.v_mut());
      if (n == 0) {
        return List<uint64_t>::nil();
      } else {
        uint64_t m = n - 1;
        return List<uint64_t>::cons(crane::unbox(x), take(m, *t));
      }
    }
  } else {
    if (crane::holds_alternative<List<uint64_t>::Nil>(l.v_mut())) {
      return List<uint64_t>::nil();
    } else {
      auto &[x, t] = crane::get<List<uint64_t>::Cons>(l.v_mut());
      if (n == 0) {
        return List<uint64_t>::nil();
      } else {
        uint64_t m = n - 1;
        return List<uint64_t>::cons(crane::unbox(x), take(m, *t));
      }
    }
  }
}

List<uint64_t> ReuseListShapes::ins(uint64_t k, List<uint64_t> s) {
  if (crane::holds_alternative<List<uint64_t>::Nil>(s.v())) {
    return List<uint64_t>::cons(k, List<uint64_t>::nil());
  } else {
    const auto &[y, t] = crane::get<List<uint64_t>::Cons>(s.v());
    if (k < crane::unbox(y)) {
      return List<uint64_t>::cons(k, s);
    }
    return k == crane::unbox(y)
        ? List<uint64_t>::cons(k, crane::child(t))
        : List<uint64_t>::cons(crane::unbox(y), ins(k, *t));
  }
}

ReuseListShapes::frames
ReuseListShapes::add_to_frame(const ReuseListShapes::mem &m, uint64_t k) {
  const ReuseListShapes::frames &s = m.stack;
  if (crane::holds_alternative<ReuseListShapes::frames::Single>(s.v())) {
    const auto &[f] = crane::get<ReuseListShapes::frames::Single>(s.v());
    return frames::single(List<uint64_t>::cons(k, crane::child(f)));
  } else {
    const auto &[f, rest] = crane::get<ReuseListShapes::frames::Push>(s.v());
    return frames::push(List<uint64_t>::cons(k, crane::child(f)),
                        crane::child(rest));
  }
}

ReuseListShapes::frames
ReuseListShapes::add_to_frame_(const ReuseListShapes::mem &m, uint64_t k) {
  const ReuseListShapes::frames &s = m.stack;
  const crane::obj &_x = m.top;
  if (crane::holds_alternative<ReuseListShapes::frames::Single>(s.v())) {
    const auto &[f] = crane::get<ReuseListShapes::frames::Single>(s.v());
    return frames::single(List<uint64_t>::cons(k, crane::child(f)));
  } else {
    const auto &[f, rest] = crane::get<ReuseListShapes::frames::Push>(s.v());
    return frames::push(List<uint64_t>::cons(k, crane::child(f)),
                        crane::child(rest));
  }
}
