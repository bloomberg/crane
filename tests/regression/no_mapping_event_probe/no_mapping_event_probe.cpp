#include "no_mapping_event_probe.h"

void NoMappingEventProbe::draw_hidden_tile(uint64_t x, uint64_t y) {
  reproE::hidden(x, y);
}

void NoMappingEventProbe::draw_revealed_tile(uint64_t x, uint64_t y) {
  reproE::revealed(x, y);
}

void NoMappingEventProbe::loop(uint64_t x, uint64_t y,
                               const List<bool> &cells) {
  if (std::holds_alternative<List<bool>::Nil>(cells.v())) {
    return;
  } else {
    const auto &[revealed, rest] = std::get<List<bool>::Cons>(cells.v());
    {
      if (revealed) {
        draw_revealed_tile(x, y);
      } else {
        draw_hidden_tile(x, y);
      }
    }
    loop(x + cell_size, y, *rest);
  }
}
