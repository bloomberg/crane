// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#pragma once
#include <string>
#include <vector>

namespace crane {

// The command line, the program's name first, as `main` was given it
// (Monads/ArgsDefs.v).  The `main` that Crane makes records it before anything
// else runs; nothing changes it afterwards.
inline std::vector<std::string> arguments;

} // namespace crane
