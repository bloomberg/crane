#include "program_wf.h"

std::optional<uint64_t>
ProgramWf::jump_target(const ProgramWf::instruction &i) {
  if (std::holds_alternative<ProgramWf::instruction::JUN>(i.v())) {
    const auto &[a] = std::get<ProgramWf::instruction::JUN>(i.v());
    return std::make_optional<uint64_t>(a);
  } else if (std::holds_alternative<ProgramWf::instruction::JMS>(i.v())) {
    const auto &[a] = std::get<ProgramWf::instruction::JMS>(i.v());
    return std::make_optional<uint64_t>(a);
  } else {
    return std::optional<uint64_t>();
  }
}
