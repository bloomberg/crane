#include "immediate_match_owned_scrutinee.h"

Nat ImmediateMatchOwnedScrutinee::count(const List<Nat> &l) {
  if (std::holds_alternative<List<Nat>::Nil>(l.v())) {
    return Nat::o();
  } else {
    const auto &[_, r] = std::get<List<Nat>::Cons>(l.v());
    return Nat::s(count(*r));
  }
}

std::optional<Nat> ImmediateMatchOwnedScrutinee::pred_count(List<Nat> l) {
  Nat n = count(l);
  crane::fn<Nat(Nat)> g = [=, l = std::move(l)](const Nat &k) {
    return count(List<Nat>::cons(k, l));
  };
  return std::make_optional<Nat>([&]() {
    if (std::holds_alternative<Nat::O>(n.v_mut())) {
      return Nat::o();
    } else {
      auto &[k] = std::get<Nat::S>(n.v_mut());
      return g(*k);
    }
  }());
}

bool ImmediateMatchOwnedScrutinee::check() {
  auto _cs = pred_count(List<Nat>::cons(
      Nat::s(Nat::o()),
      List<Nat>::cons(
          Nat::s(Nat::s(Nat::o())),
          List<Nat>::cons(Nat::s(Nat::s(Nat::s(Nat::o()))),
                          List<Nat>::nil()))));
  if (_cs.has_value()) {
    const Nat &n = *_cs;
    if (std::holds_alternative<Nat::O>(n.v())) {
      return false;
    } else {
      const auto &[n0] = std::get<Nat::S>(n.v());
      auto &&_sv0 = *n0;
      if (std::holds_alternative<Nat::O>(_sv0.v())) {
        return false;
      } else {
        const auto &[n1] = std::get<Nat::S>(_sv0.v());
        auto &&_sv1 = *n1;
        if (std::holds_alternative<Nat::O>(_sv1.v())) {
          return false;
        } else {
          const auto &[n2] = std::get<Nat::S>(_sv1.v());
          auto &&_sv2 = *n2;
          if (std::holds_alternative<Nat::O>(_sv2.v())) {
            return false;
          } else {
            const auto &[n3] = std::get<Nat::S>(_sv2.v());
            auto &&_sv = *n3;
            if (std::holds_alternative<Nat::O>(_sv.v())) {
              return true;
            } else {
              return false;
            }
          }
        }
      }
    }
  } else {
    return false;
  }
}
