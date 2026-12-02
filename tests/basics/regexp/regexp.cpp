#include "regexp.h"

bool Matcher::char_eq(int64_t x, int64_t y) {
  bool b = x == y;
  if (b) {
    return true;
  }
  return false;
}

bool Matcher::regexp_eq(const Matcher::regexp &r, const Matcher::regexp &x) {
  if (std::holds_alternative<Matcher::regexp::Any>(r.v())) {
    if (std::holds_alternative<Matcher::regexp::Any>(x.v())) {
      return true;
    } else {
      return false;
    }
  } else if (std::holds_alternative<Matcher::regexp::Char>(r.v())) {
    const auto &[c] = std::get<Matcher::regexp::Char>(r.v());
    if (std::holds_alternative<Matcher::regexp::Char>(x.v())) {
      const auto &[c0] = std::get<Matcher::regexp::Char>(x.v());
      if (char_eq(c, c0)) {
        return true;
      }
      return false;
    } else {
      return false;
    }
  } else if (std::holds_alternative<Matcher::regexp::Eps>(r.v())) {
    if (std::holds_alternative<Matcher::regexp::Eps>(x.v())) {
      return true;
    } else {
      return false;
    }
  } else if (std::holds_alternative<Matcher::regexp::Cat>(r.v())) {
    const auto &[r2, r3] = std::get<Matcher::regexp::Cat>(r.v());
    if (std::holds_alternative<Matcher::regexp::Cat>(x.v())) {
      const auto &[r4, r5] = std::get<Matcher::regexp::Cat>(x.v());
      if (regexp_eq(*r2, *r4)) {
        if (regexp_eq(*r3, *r5)) {
          return true;
        }
        return false;
      }
      return false;
    } else {
      return false;
    }
  } else if (std::holds_alternative<Matcher::regexp::Alt>(r.v())) {
    const auto &[r2, r3] = std::get<Matcher::regexp::Alt>(r.v());
    if (std::holds_alternative<Matcher::regexp::Alt>(x.v())) {
      const auto &[r4, r5] = std::get<Matcher::regexp::Alt>(x.v());
      if (regexp_eq(*r2, *r4)) {
        if (regexp_eq(*r3, *r5)) {
          return true;
        }
        return false;
      }
      return false;
    } else {
      return false;
    }
  } else if (std::holds_alternative<Matcher::regexp::Zero>(r.v())) {
    if (std::holds_alternative<Matcher::regexp::Zero>(x.v())) {
      return true;
    } else {
      return false;
    }
  } else {
    const auto &[r0] = std::get<Matcher::regexp::Star>(r.v());
    if (std::holds_alternative<Matcher::regexp::Star>(x.v())) {
      const auto &[r2] = std::get<Matcher::regexp::Star>(x.v());
      if (regexp_eq(*r0, *r2)) {
        return true;
      }
      return false;
    } else {
      return false;
    }
  }
}

Matcher::regexp Matcher::OptCat(const Matcher::regexp &r2,
                                const Matcher::regexp &r3) {
  if (std::holds_alternative<Matcher::regexp::Eps>(r2.v())) {
    return r3;
  } else if (std::holds_alternative<Matcher::regexp::Zero>(r2.v())) {
    return regexp::zero();
  } else {
    if (std::holds_alternative<Matcher::regexp::Eps>(r3.v())) {
      return r2;
    } else if (std::holds_alternative<Matcher::regexp::Zero>(r3.v())) {
      return regexp::zero();
    } else {
      return regexp::cat(r2, r3);
    }
  }
}

Matcher::regexp Matcher::OptAlt(const Matcher::regexp &r2,
                                const Matcher::regexp &r3) {
  if (std::holds_alternative<Matcher::regexp::Zero>(r2.v())) {
    return r3;
  } else {
    if (std::holds_alternative<Matcher::regexp::Zero>(r3.v())) {
      return r2;
    } else {
      if (regexp_eq(r2, r3)) {
        return r2;
      }
      return regexp::alt(r2, r3);
    }
  }
}

Matcher::regexp Matcher::null(const Matcher::regexp &r) {
  if (std::holds_alternative<Matcher::regexp::Eps>(r.v())) {
    return regexp::eps();
  } else if (std::holds_alternative<Matcher::regexp::Cat>(r.v())) {
    const auto &[r2, r3] = std::get<Matcher::regexp::Cat>(r.v());
    return OptCat(null(*r2), null(*r3));
  } else if (std::holds_alternative<Matcher::regexp::Alt>(r.v())) {
    const auto &[r2, r3] = std::get<Matcher::regexp::Alt>(r.v());
    return OptAlt(null(*r2), null(*r3));
  } else if (std::holds_alternative<Matcher::regexp::Star>(r.v())) {
    return regexp::eps();
  } else {
    return regexp::zero();
  }
}

bool Matcher::accepts_null(const Matcher::regexp &r) {
  return regexp_eq(null(r), regexp::eps());
}

Matcher::regexp Matcher::deriv(const Matcher::regexp &r, int64_t c) {
  if (std::holds_alternative<Matcher::regexp::Any>(r.v())) {
    return regexp::eps();
  } else if (std::holds_alternative<Matcher::regexp::Char>(r.v())) {
    const auto &[c_] = std::get<Matcher::regexp::Char>(r.v());
    return char_eq(c, c_) ? regexp::eps() : regexp::zero();
  } else if (std::holds_alternative<Matcher::regexp::Cat>(r.v())) {
    const auto &[r2, r3] = std::get<Matcher::regexp::Cat>(r.v());
    return OptAlt(OptCat(deriv(*r2, c), *r3), OptCat(null(*r2), deriv(*r3, c)));
  } else if (std::holds_alternative<Matcher::regexp::Alt>(r.v())) {
    const auto &[r2, r3] = std::get<Matcher::regexp::Alt>(r.v());
    return OptAlt(deriv(*r2, c), deriv(*r3, c));
  } else if (std::holds_alternative<Matcher::regexp::Star>(r.v())) {
    const auto &[r0] = std::get<Matcher::regexp::Star>(r.v());
    return OptCat(deriv(*r0, c), regexp::star(crane::shared_child(r0)));
  } else {
    return regexp::zero();
  }
}

Matcher::regexp Matcher::derivs(Matcher::regexp r, const List<int64_t> &cs) {
  if (std::holds_alternative<List<int64_t>::Nil>(cs.v())) {
    return r;
  } else {
    const auto &[c, cs_] = std::get<List<int64_t>::Cons>(cs.v());
    return derivs(deriv(r, c), *cs_);
  }
}

bool Matcher::deriv_parse(Matcher::regexp r, const List<int64_t> &cs) {
  if (accepts_null(derivs(std::move(r), cs))) {
    return true;
  }
  return false;
}

bool Matcher::NullEpsOrZero(const Matcher::regexp &r) {
  if (std::holds_alternative<Matcher::regexp::Eps>(r.v())) {
    return true;
  } else if (std::holds_alternative<Matcher::regexp::Cat>(r.v())) {
    const auto &[r2, r3] = std::get<Matcher::regexp::Cat>(r.v());
    if (NullEpsOrZero(*r2)) {
      if (NullEpsOrZero(*r3)) {
        return true;
      }
      return false;
    }
    if (NullEpsOrZero(*r3)) {
      return false;
    }
    return false;
  } else if (std::holds_alternative<Matcher::regexp::Alt>(r.v())) {
    const auto &[r2, r3] = std::get<Matcher::regexp::Alt>(r.v());
    if (NullEpsOrZero(*r2)) {
      if (NullEpsOrZero(*r3)) {
        return true;
      }
      return true;
    }
    if (NullEpsOrZero(*r3)) {
      return true;
    }
    return false;
  } else if (std::holds_alternative<Matcher::regexp::Star>(r.v())) {
    return true;
  } else {
    return false;
  }
}

bool Matcher::parse(Matcher::regexp r, const List<int64_t> &cs) {
  bool b = deriv_parse(std::move(r), cs);
  if (b) {
    return true;
  }
  return false;
}

bool Matcher::parse_bool(Matcher::regexp r, const List<int64_t> &cs) {
  if (parse(std::move(r), cs)) {
    return true;
  }
  return false;
}
