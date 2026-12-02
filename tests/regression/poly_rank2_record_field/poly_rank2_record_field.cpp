#include "poly_rank2_record_field.h"

List<Bool_> PolyRank2RecordField::test1(const List<Nat> &l) {
  return run<Nat, Bool_>(m, [](const Nat &x) { return x.eqb(Nat::o()); }, l);
}

List<Nat> PolyRank2RecordField::test2(const List<Bool_> &l) {
  return run<Bool_, Nat>(
      m,
      [](Bool_ b) -> Nat {
        switch (b) {
        case Bool_::TRUE_: {
          return Nat::s(Nat::o());
        }
        case Bool_::FALSE_: {
          return Nat::o();
        }
        default:
          std::unreachable();
        }
      },
      l);
}
