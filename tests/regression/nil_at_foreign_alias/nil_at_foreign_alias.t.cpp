#include "NilAtForeignAlias.h"

#include <cassert>
#include <variant>

int main() {
  using Nat = Datatypes::Nat;
  using Outcome = NilOutcomeLib::Outcome<Nat>;
  using Labels = Datatypes::List<NilAliasLib::label>;
  const Outcome outcome = NilAtForeignAlias::finish(Nat::s(Nat::o()));
  assert(std::holds_alternative<Outcome::Done>(outcome.v()));
  const auto &done = std::get<Outcome::Done>(outcome.v());
  assert(std::holds_alternative<Labels::Nil>(done.a0.v()));
  assert(std::holds_alternative<Nat::S>(done.a1.v()));
  return 0;
}
