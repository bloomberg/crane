#include "region_patch_write.h"

List<uint64_t>
RegionPatchWrite::update_region(const List<uint64_t> &rom, uint64_t base,
                                const List<uint64_t> &bytes) {
  if (std::holds_alternative<List<uint64_t>::Nil>(rom.v())) {
    return List<uint64_t>::nil();
  } else {
    const auto &[r, rom_] = std::get<List<uint64_t>::Cons>(rom.v());
    if (base == 0) {
      if (std::holds_alternative<List<uint64_t>::Nil>(bytes.v())) {
        return List<uint64_t>::cons(r, crane::shared_child(rom_));
      } else {
        const auto &[b, bytes_] = std::get<List<uint64_t>::Cons>(bytes.v());
        return List<uint64_t>::cons(b, update_region(*rom_, 0, *bytes_));
      }
    } else {
      uint64_t n = base - 1;
      return List<uint64_t>::cons(r, update_region(*rom_, n, bytes));
    }
  }
}
