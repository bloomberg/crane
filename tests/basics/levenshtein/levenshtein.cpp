#include "levenshtein.h"

Levenshtein::chain Levenshtein::same_chain(const String &s) {
  if (std::holds_alternative<String::EmptyString>(s.v())) {
    return chain::empty();
  } else {
    const auto &[a, s0] = std::get<String::String0>(s.v());
    return chain::skip(a, *s0, *s0, Nat::o(), same_chain(*s0));
  }
}

Levenshtein::chain Levenshtein::inserts_chain(const String &s1, String s2) {
  if (std::holds_alternative<String::EmptyString>(s1.v())) {
    auto f_impl = [](auto &_self_f, const String &s) -> Levenshtein::chain {
      if (std::holds_alternative<String::EmptyString>(s.v())) {
        return chain::empty();
      } else {
        const auto &[a, s0] = std::get<String::String0>(s.v());
        return chain::skip(a, *s0, *s0, Nat::o(), _self_f(_self_f, *s0));
      }
    };
    return f_impl(f_impl, s2);
  } else {
    const auto &[a, s] = std::get<String::String0>(s1.v());
    return inserts_chain(*s, s2).insert_chain(a, s2, s->append(s2),
                                              s->length());
  }
}

Levenshtein::chain Levenshtein::inserts_chain_empty(const String &s) {
  if (std::holds_alternative<String::EmptyString>(s.v())) {
    return chain::empty();
  } else {
    const auto &[a, s0] = std::get<String::String0>(s.v());
    return inserts_chain_empty(*s0).insert_chain(a, String::emptystring(), *s0,
                                                 s0->length());
  }
}

Levenshtein::chain Levenshtein::deletes_chain(const String &s1, String s2) {
  if (std::holds_alternative<String::EmptyString>(s1.v())) {
    return same_chain(s2);
  } else {
    const auto &[a, s] = std::get<String::String0>(s1.v());
    return deletes_chain(*s, s2).delete_chain(a, s->append(s2), s2,
                                              s->length());
  }
}

Levenshtein::chain Levenshtein::deletes_chain_empty(const String &s) {
  if (std::holds_alternative<String::EmptyString>(s.v())) {
    return chain::empty();
  } else {
    const auto &[a, s0] = std::get<String::String0>(s.v());
    return deletes_chain_empty(*s0).delete_chain(a, *s0, String::emptystring(),
                                                 s0->length());
  }
}

Levenshtein::chain Levenshtein::aux_both_empty(const String &, const String &) {
  return chain::empty();
}

SigT<Nat, Levenshtein::chain> Levenshtein::levenshtein_chain(String s,
                                                             const String &x) {
  auto levenshtein_chain1_impl =
      [&](auto &_self_levenshtein_chain1,
          const String &t) -> SigT<Nat, Levenshtein::chain> {
        if (std::holds_alternative<String::EmptyString>(s.v())) {
          if (std::holds_alternative<String::EmptyString>(t.v())) {
            return SigT<Nat, Levenshtein::chain>::existt(Nat::o(),
                                                         aux_both_empty(s, t));
          } else {
            return SigT<Nat, Levenshtein::chain>::existt(t.length(),
                                                         inserts_chain_empty(t));
          }
        } else {
          const auto &[x0, xs] = std::get<String::String0>(s.v());
          if (std::holds_alternative<String::EmptyString>(t.v())) {
            return SigT<Nat, Levenshtein::chain>::existt(
                s.length(), deletes_chain_empty(
                                String::string0(x0, crane::shared_child(xs))));
          } else {
            const auto &[y, ys] = std::get<String::String0>(t.v());
            switch (x0.ascii_dec(y)) {
            case Sumbool::LEFT: {
              const auto &_sv1 = levenshtein_chain(*xs, *ys);
              const auto &[n, c] = _sv1;
              return SigT<Nat, Levenshtein::chain>::existt(
                  n, c.aux_eq_char(s, t, x0, *xs, y, *ys, n));
              break;
            }
            case Sumbool::RIGHT: {
              const auto &_sv2 =
                  _self_levenshtein_chain1(_self_levenshtein_chain1, *ys);
              const auto &[n1, r1] = _sv2;
              const auto &_sv3 = levenshtein_chain(
                  *xs, String::string0(y, crane::shared_child(ys)));
              const auto &[n2, r2] = _sv3;
              const auto &_sv4 = levenshtein_chain(*xs, *ys);
              const auto &[n3, r3] = _sv4;
              Levenshtein::chain r1_ = r1.aux_insert(s, t, x0, *xs, y, *ys, n1);
              Levenshtein::chain r2_ = r2.aux_delete(s, t, x0, *xs, y, *ys, n2);
              Levenshtein::chain r3_ = r3.aux_update(s, t, x0, *xs, y, *ys, n3);
              return min3_app<SigT<Nat, Levenshtein::chain>>(
                  SigT<Nat, Levenshtein::chain>::existt(Nat::s(n1),
                                                        std::move(r1_)),
                  SigT<Nat, Levenshtein::chain>::existt(Nat::s(n2),
                                                        std::move(r2_)),
                  SigT<Nat, Levenshtein::chain>::existt(Nat::s(n3),
                                                        std::move(r3_)),
                  [](const SigT<Nat, Levenshtein::chain> &_x) {
                    return _x.projT1();
                  });
              break;
            }
            default:
              std::unreachable();
            }
          }
        }
      };
  return levenshtein_chain1_impl(levenshtein_chain1_impl, x);
}

Nat Levenshtein::levenshtein_computed(String s, const String &t) {
  return levenshtein_chain(std::move(s), t).projT1();
}

Nat Levenshtein::levenshtein(String s, const String &t) {
  return levenshtein_computed(std::move(s), t);
}

Sumbool Bool::bool_dec(Bool_ b1, Bool_ b2) {
  switch (b1) {
  case Bool_::TRUE_: {
    switch (b2) {
    case Bool_::TRUE_: {
      return Sumbool::LEFT;
    }
    case Bool_::FALSE_: {
      return Sumbool::RIGHT;
    }
    default:
      std::unreachable();
    }
    break;
  }
  case Bool_::FALSE_: {
    switch (b2) {
    case Bool_::TRUE_: {
      return Sumbool::RIGHT;
    }
    case Bool_::FALSE_: {
      return Sumbool::LEFT;
    }
    default:
      std::unreachable();
    }
    break;
  }
  default:
    std::unreachable();
  }
}
