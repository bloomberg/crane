#pragma once
/// @file
/// A partial application of a functor's member, under separate extraction,
/// whose callee's signature names an alias the call's own types do not.
///
/// <tt>LX\.lex</tt> (Inst.v, an application of `LexFn` from Lib.v) returns
/// <tt>list LX\.D\.Token * list nat</tt>, `Token` an alias of `nat * nat`. Here
/// <tt>LX\.lex [1; 2; 3]</tt> is handed to <tt>SL\.lex_with</tt> and
/// eta-expanded into a
/// lambda whose return type is read off <tt>LX\.lex</tt>'s signature, naming
/// `Inst::LX::D::Token`.  Reduced from a higher-order `lex_sem_with` variant
/// of ParseALot's lexer hoist (`lex_sem_with (lex_M_pre json_srules)`), which
/// hit the same anomaly at <tt>LXR\.Mem\.STT\.Defs\.Coredefs\.Token</tt>.
///
/// Expected: compiles; `result = 3`.
///
/// Fixed: anomaly "Crane: a declaration names the type head of
/// ...Inst.LX.D.Token, which resolving it did not ask for.".  The names a
/// unit refers to were planned from its Core terms and types, where the
/// alias is unfolded, and from a callee's signature only for a member of a
/// functor parameter; a call is written against every callee's signature,
/// which is now walked for each.

#include <cstdint>
#include <utility>

#include "Datatypes.h"
#include "Inst.h"

namespace SepExtCalleeAliasTypeHead {
uint64_t lex_rules(const Datatypes::List<uint64_t> &x0_);
const uint64_t result = lex_rules(Datatypes::template List<uint64_t>::cons(
    UINT64_C(4), Datatypes::template List<uint64_t>::nil()));
} // namespace SepExtCalleeAliasTypeHead
