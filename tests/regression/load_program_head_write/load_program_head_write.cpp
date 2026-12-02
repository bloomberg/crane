#include "load_program_head_write.h"

List<uint64_t> LoadProgramHeadWrite::update_nth(uint64_t n, uint64_t x,
                                                const List<uint64_t> &l) {
  if (n == 0) {
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      return l;
    } else {
      const auto &[_, xs] = std::get<List<uint64_t>::Cons>(l.v());
      return List<uint64_t>::cons(x, crane::shared_child(xs));
    }
  } else {
    uint64_t n_ = n - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      return l;
    } else {
      const auto &[y, ys] = std::get<List<uint64_t>::Cons>(l.v());
      return List<uint64_t>::cons(y, update_nth(n_, x, *ys));
    }
  }
}

LoadProgramHeadWrite::state
LoadProgramHeadWrite::set_prom_params(const LoadProgramHeadWrite::state &s,
                                      uint64_t addr, uint64_t data,
                                      bool enable) {
  return state{s.rom, addr, data, enable};
}

LoadProgramHeadWrite::state
LoadProgramHeadWrite::execute_wpm(const LoadProgramHeadWrite::state &s) {
  List<uint64_t> new_rom;
  if (s.prom_enable) {
    new_rom = update_nth(s.prom_addr, s.prom_data, s.rom);
  } else {
    new_rom = s.rom;
  }
  return state{std::move(new_rom), s.prom_addr, s.prom_data, s.prom_enable};
}

LoadProgramHeadWrite::state
LoadProgramHeadWrite::load_program(LoadProgramHeadWrite::state s, uint64_t base,
                                   const List<uint64_t> &bytes) {
  if (std::holds_alternative<List<uint64_t>::Nil>(bytes.v())) {
    return s;
  } else {
    const auto &[b, rest] = std::get<List<uint64_t>::Cons>(bytes.v());
    LoadProgramHeadWrite::state s2 =
        execute_wpm(set_prom_params(s, base, b, true));
    auto _once1 = base + 1;
    return load_program(std::move(s2), _once1 % UINT64_C(4096), *rest);
  }
}
