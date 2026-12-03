#include "immediate_match_owned_scrutinee.h"

Nat ImmediateMatchOwnedScrutinee::count(const List<Nat> &l) {
  if (std::holds_alternative<List<Nat>::Nil>(l.v())) {
    return Nat::o();
  }
  const auto &[_, r] = std::get<List<Nat>::Cons>(l.v());
  return Nat::s(count(*r));
}

std::optional<Nat> ImmediateMatchOwnedScrutinee::pred_count(List<Nat> l) {
  Nat n = count(l);
  crane::fn<Nat(Nat)> g =
      [=, l = std::move(l)](const Nat &) { return Nat::s(count(l)); };
  return std::make_optional<Nat>([&]() {
    if (std::holds_alternative<Nat::O>(n.v())) {
      return Nat::o();
    }
    const auto &[k] = std::get<Nat::S>(n.v());
    return g(*k);
  }());
}

bool ImmediateMatchOwnedScrutinee::check() {
  auto _cs =
      pred_count(List<Nat>::of({Nat::s(Nat::o()), Nat::s(Nat::s(Nat::o())),
                                Nat::s(Nat::s(Nat::s(Nat::o())))}));
  if (_cs.has_value()) {
    const Nat &n = *_cs;
    if (std::holds_alternative<Nat::O>(n.v())) {
      return false;
    }
    const auto &[n0] = std::get<Nat::S>(n.v());
    if (std::holds_alternative<Nat::O>(n0->v())) {
      return false;
    }
    const auto &[n1] = std::get<Nat::S>(n0->v());
    if (std::holds_alternative<Nat::O>(n1->v())) {
      return false;
    }
    const auto &[n2] = std::get<Nat::S>(n1->v());
    if (std::holds_alternative<Nat::O>(n2->v())) {
      return false;
    }
    const auto &[n3] = std::get<Nat::S>(n2->v());
    if (std::holds_alternative<Nat::O>(n3->v())) {
      return true;
    }
    return false;
  } else {
    return false;
  }
}
