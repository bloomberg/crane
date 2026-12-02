#include "SepExtEponymousFileRecord.h"

#include "CFG.h"

namespace SepExtEponymousFileRecord {
std::pair<bool, bool> use_it(const CFG::cfg<bool> &c) {
  return CFG::first_twice<bool>(c);
}
} // namespace SepExtEponymousFileRecord
