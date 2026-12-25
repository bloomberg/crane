#include "SepExtCalleeAliasTypeHead.h"

#include "Datatypes.h"
#include "Inst.h"

namespace SepExtCalleeAliasTypeHead {
uint64_t lex_rules(const Datatypes::List<uint64_t> &code) {
  return Inst::SL::lex_with(
      []() {
        auto _pa0 = Datatypes::List<uint64_t>::of({1, 2, 3});
        return [=](Datatypes::List<uint64_t> _x0)
            -> std::pair<Datatypes::List<Inst::LX::D::Token>, Datatypes::List<uint64_t>> {
          return Inst::LX::lex(_pa0, std::move(_x0));
        };
      }(),
      code);
}

const uint64_t result = lex_rules(
    Datatypes::List<uint64_t>::cons(4, Datatypes::List<uint64_t>::nil()));
} // namespace SepExtCalleeAliasTypeHead
