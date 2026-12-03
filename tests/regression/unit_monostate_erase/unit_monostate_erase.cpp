#include "unit_monostate_erase.h"

void UnitMonostateErase::seq_if(bool b) {
  {
    if (b) {
      std::cout << "yes" << '\n';
    }
  }
  std::cout << "done" << '\n';
}

void UnitMonostateErase::seq_if_both(bool b) {
  {
    if (b) {
      std::cout << "A" << '\n';
    } else {
      std::cout << "B" << '\n';
    }
  }
  std::cout << "done" << '\n';
}

void UnitMonostateErase::match_unit_tail(UnitMonostateErase::Color c) {
  [&]() -> void {
    switch (c) {
    case Color::RED: {
      return;
    }
    case Color::GREEN: {
      std::cout << "green" << '\n';
      return;
    }
    case Color::BLUE: {
      std::cout << "blue" << '\n';
      return;
    }
    default:
      std::unreachable();
    }
  }();
}

void UnitMonostateErase::match_then_next(UnitMonostateErase::Color c) {
  [&]() -> void {
    switch (c) {
    case Color::RED: {
      return;
    }
    case Color::GREEN: {
      std::cout << "green" << '\n';
      return;
    }
    case Color::BLUE: {
      std::cout << "blue" << '\n';
      return;
    }
    default:
      std::unreachable();
    }
  }();
  std::cout << "after match" << '\n';
}

void UnitMonostateErase::chained_ifs(bool b1, bool b2) {
  {
    if (b1) {
      std::cout << "b1" << '\n';
    }
  }
  {
    if (b2) {
      std::cout << "b2" << '\n';
    }
  }
  std::cout << "end" << '\n';
}

void UnitMonostateErase::nested_matches(UnitMonostateErase::Color c1,
                                        UnitMonostateErase::Color c2) {
  [&]() -> void {
    switch (c1) {
    case Color::RED: {
      return [&]() -> void {
        switch (c2) {
        case Color::RED: {
          std::cout << "RR" << '\n';
          return;
        }
        case Color::GREEN: {
          std::cout << "RG" << '\n';
          return;
        }
        case Color::BLUE: {
          return;
        }
        default:
          std::unreachable();
        }
      }();
    }
    case Color::GREEN: {
      std::cout << "G" << '\n';
      return;
    }
    case Color::BLUE: {
      return;
    }
    default:
      std::unreachable();
    }
  }();
  std::cout << "end" << '\n';
}
