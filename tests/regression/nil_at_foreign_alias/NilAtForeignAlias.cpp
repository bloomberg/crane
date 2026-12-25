#include "NilAtForeignAlias.h"

#include "Datatypes.h"
#include "NilAliasLib.h"
#include "NilOutcomeLib.h"

namespace NilAtForeignAlias {
NilOutcomeLib::Outcome<Datatypes::Nat> finish(const Datatypes::Nat &n) {
  return NilOutcomeLib::Outcome<Datatypes::Nat>::done(
      Datatypes::List<NilAliasLib::label>::nil(), n);
}
} // namespace NilAtForeignAlias
