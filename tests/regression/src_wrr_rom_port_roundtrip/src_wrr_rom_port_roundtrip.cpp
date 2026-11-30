#include "src_wrr_rom_port_roundtrip.h"

uint64_t SrcWrrRomPortRoundtrip::get_reg(const SrcWrrRomPortRoundtrip::state &s,
                                         uint64_t r) {
  return ListDef::template nth<uint64_t>(r, s.regs, UINT64_C(0));
}

uint64_t
SrcWrrRomPortRoundtrip::get_reg_pair(const SrcWrrRomPortRoundtrip::state &s,
                                     uint64_t r) {
  uint64_t base = std::sub_sat(r, r % 2);
  return get_reg(s, base) * 16 + get_reg(s, base + 1);
}

SrcWrrRomPortRoundtrip::state
SrcWrrRomPortRoundtrip::execute_src(const SrcWrrRomPortRoundtrip::state &s,
                                    uint64_t r) {
  return state{s.regs, s.acc, s.rom_ports, get_reg_pair(s, r) / 16};
}

SrcWrrRomPortRoundtrip::state
SrcWrrRomPortRoundtrip::execute_wrr(const SrcWrrRomPortRoundtrip::state &s) {
  return state{s.regs, s.acc,
               update_nth<uint64_t>(s.sel_rom, s.acc, s.rom_ports), s.sel_rom};
}
