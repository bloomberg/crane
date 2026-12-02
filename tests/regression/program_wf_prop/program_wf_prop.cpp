#include "program_wf_prop.h"

std::optional<uint64_t>
ProgramWfProp::jump_target(const ProgramWfProp::instruction &i) {
  if (std::holds_alternative<ProgramWfProp::instruction::JUN>(i.v())) {
    const auto &[a] = std::get<ProgramWfProp::instruction::JUN>(i.v());
    return std::make_optional<uint64_t>(a);
  } else if (std::holds_alternative<ProgramWfProp::instruction::JMS>(i.v())) {
    const auto &[a] = std::get<ProgramWfProp::instruction::JMS>(i.v());
    return std::make_optional<uint64_t>(a);
  } else {
    return std::optional<uint64_t>();
  }
}
