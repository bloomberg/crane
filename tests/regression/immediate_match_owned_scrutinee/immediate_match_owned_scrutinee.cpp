#include "immediate_match_owned_scrutinee.h"

Nat ImmediateMatchOwnedScrutinee::count(const List<Nat> &l) {
  if (std::holds_alternative<typename List<Nat>::Nil>(l.v())) {
    return Nat::o();
  } else {
    const auto &[_, a1] = std::get<typename List<Nat>::Cons>(l.v());
    return Nat::s(count(*a1));
  }
}

std::optional<Nat> ImmediateMatchOwnedScrutinee::pred_count(List<Nat> l) {
  Nat n = count(l);
  crane::fn<Nat(Nat)> g = [=, l = std::move(l)](const Nat &k) {
    return count(List<Nat>::cons(k, l));
  };
  return std::make_optional<Nat>([&]() {
    if (std::holds_alternative<typename Nat::O>(n.v_mut())) {
      return Nat::o();
    } else {
      auto &[a0] = std::get<typename Nat::S>(n.v_mut());
      return g(*a0);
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
    if (std::holds_alternative<typename Nat::O>(n.v())) {
      return false;
    } else {
      const auto &[a0] = std::get<typename Nat::S>(n.v());
      auto &&_sv0 = *a0;
      if (std::holds_alternative<typename Nat::O>(_sv0.v())) {
        return false;
      } else {
        const auto &[a00] = std::get<typename Nat::S>(_sv0.v());
        auto &&_sv1 = *a00;
        if (std::holds_alternative<typename Nat::O>(_sv1.v())) {
          return false;
        } else {
          const auto &[a01] = std::get<typename Nat::S>(_sv1.v());
          auto &&_sv2 = *a01;
          if (std::holds_alternative<typename Nat::O>(_sv2.v())) {
            return false;
          } else {
            const auto &[a02] = std::get<typename Nat::S>(_sv2.v());
            auto &&_sv = *a02;
            if (std::holds_alternative<typename Nat::O>(_sv.v())) {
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
