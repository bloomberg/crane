#include "large_enum.h"

uint64_t LargeEnum::color_to_nat(LargeEnum::Color c) {
  switch (c) {
  case Color::RED: {
    return 0;
  }
  case Color::ORANGE: {
    return 1;
  }
  case Color::YELLOW: {
    return 2;
  }
  case Color::GREEN: {
    return 3;
  }
  case Color::BLUE: {
    return 4;
  }
  case Color::INDIGO: {
    return 5;
  }
  case Color::VIOLET: {
    return 6;
  }
  case Color::BLACK: {
    return 7;
  }
  case Color::WHITE: {
    return 8;
  }
  case Color::GRAY: {
    return 9;
  }
  case Color::BROWN: {
    return 10;
  }
  case Color::PINK: {
    return 11;
  }
  default:
    std::unreachable();
  }
}

bool LargeEnum::is_warm(LargeEnum::Color c) {
  switch (c) {
  case Color::RED: {
    return true;
  }
  case Color::ORANGE: {
    return true;
  }
  case Color::YELLOW: {
    return true;
  }
  case Color::BROWN: {
    return true;
  }
  case Color::PINK: {
    return true;
  }
  default: {
    return false;
  }
  }
}

bool LargeEnum::is_neutral(LargeEnum::Color c) {
  switch (c) {
  case Color::BLACK: {
    return true;
  }
  case Color::WHITE: {
    return true;
  }
  case Color::GRAY: {
    return true;
  }
  default: {
    return false;
  }
  }
}

uint64_t LargeEnum::tok_to_nat(const LargeEnum::tok &t) {
  if (std::holds_alternative<typename LargeEnum::tok::TNum>(t.v())) {
    const auto &[a0] = std::get<typename LargeEnum::tok::TNum>(t.v());
    return a0;
  } else if (std::holds_alternative<typename LargeEnum::tok::TPlus>(t.v())) {
    return 100;
  } else if (std::holds_alternative<typename LargeEnum::tok::TMinus>(t.v())) {
    return 101;
  } else if (std::holds_alternative<typename LargeEnum::tok::TStar>(t.v())) {
    return 102;
  } else if (std::holds_alternative<typename LargeEnum::tok::TSlash>(t.v())) {
    return 103;
  } else if (std::holds_alternative<typename LargeEnum::tok::TLParen>(t.v())) {
    return 104;
  } else if (std::holds_alternative<typename LargeEnum::tok::TRParen>(t.v())) {
    return 105;
  } else if (std::holds_alternative<typename LargeEnum::tok::TEq>(t.v())) {
    return 106;
  } else if (std::holds_alternative<typename LargeEnum::tok::TBang>(t.v())) {
    return 107;
  } else if (std::holds_alternative<typename LargeEnum::tok::TSemicolon>(t.v())) {
    return 108;
  } else if (std::holds_alternative<typename LargeEnum::tok::TIdent>(t.v())) {
    const auto &[a0] = std::get<typename LargeEnum::tok::TIdent>(t.v());
    return 200 + a0;
  } else {
    return 999;
  }
}

bool LargeEnum::is_operator(const LargeEnum::tok &t) {
  if (std::holds_alternative<typename LargeEnum::tok::TPlus>(t.v())) {
    return true;
  } else if (std::holds_alternative<typename LargeEnum::tok::TMinus>(t.v())) {
    return true;
  } else if (std::holds_alternative<typename LargeEnum::tok::TStar>(t.v())) {
    return true;
  } else if (std::holds_alternative<typename LargeEnum::tok::TSlash>(t.v())) {
    return true;
  } else {
    return false;
  }
}
