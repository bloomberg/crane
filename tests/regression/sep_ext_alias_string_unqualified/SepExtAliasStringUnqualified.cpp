#include "SepExtAliasStringUnqualified.h"
#include <utility>

#include "Ascii.h"
#include "Datatypes.h"
#include "String_.h"

namespace SepExtAliasStringUnqualified {
SepExtAliasStringUnqualified::M::t
SepExtAliasStringUnqualified::M::op(String::String v) {
  return hd_or<SepExtAliasStringUnqualified::M::t>(
      std::move(v), Datatypes::List<String::String>::cons(
                        String::String::string0(
                            Ascii::Ascii::ascii0(true, false, false, false,
                                                 false, true, true, false),
                            String::String::string0(
                                Ascii::Ascii::ascii0(false, true, false, false,
                                                     false, true, true, false),
                                String::String::emptystring())),
                        Datatypes::List<String::String>::nil()));
}
} // namespace SepExtAliasStringUnqualified
