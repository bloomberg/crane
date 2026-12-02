#include "concept_prereq_in_collision.h"

bool AstLike::eq(const Nat &n, const Nat &m) { return n.eqb(m); }

Ident to_ident(const Nat &n) { return Ident::global(n); }

AstLike::key key_twice(Nat k) { return k.add(k); }
