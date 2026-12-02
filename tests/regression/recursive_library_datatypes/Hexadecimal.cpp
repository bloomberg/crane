#include "Hexadecimal.h"

#include "Decimal.h"

namespace Hexadecimal {
Uint Little::succ(const Uint &d) {
  if (std::holds_alternative<Uint::Nil>(d.v())) {
    return Uint::d1(Uint::nil());
  } else if (std::holds_alternative<Uint::D0>(d.v())) {
    const auto &[d0] = std::get<Uint::D0>(d.v());
    return Uint::d1(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D1>(d.v())) {
    const auto &[d0] = std::get<Uint::D1>(d.v());
    return Uint::d2(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D2>(d.v())) {
    const auto &[d0] = std::get<Uint::D2>(d.v());
    return Uint::d3(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D3>(d.v())) {
    const auto &[d0] = std::get<Uint::D3>(d.v());
    return Uint::d4(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D4>(d.v())) {
    const auto &[d0] = std::get<Uint::D4>(d.v());
    return Uint::d5(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D5>(d.v())) {
    const auto &[d0] = std::get<Uint::D5>(d.v());
    return Uint::d6(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D6>(d.v())) {
    const auto &[d0] = std::get<Uint::D6>(d.v());
    return Uint::d7(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D7>(d.v())) {
    const auto &[d0] = std::get<Uint::D7>(d.v());
    return Uint::d8(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D8>(d.v())) {
    const auto &[d0] = std::get<Uint::D8>(d.v());
    return Uint::d9(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::D9>(d.v())) {
    const auto &[d0] = std::get<Uint::D9>(d.v());
    return Uint::da(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::Da>(d.v())) {
    const auto &[d0] = std::get<Uint::Da>(d.v());
    return Uint::db(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::Db>(d.v())) {
    const auto &[d0] = std::get<Uint::Db>(d.v());
    return Uint::dc(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::Dc>(d.v())) {
    const auto &[d0] = std::get<Uint::Dc>(d.v());
    return Uint::dd(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::Dd>(d.v())) {
    const auto &[d0] = std::get<Uint::Dd>(d.v());
    return Uint::de(crane::shared_child(d0));
  } else if (std::holds_alternative<Uint::De>(d.v())) {
    const auto &[d0] = std::get<Uint::De>(d.v());
    return Uint::df(crane::shared_child(d0));
  } else {
    const auto &[d0] = std::get<Uint::Df>(d.v());
    return Uint::d0(succ(*d0));
  }
}

Uint Little::double_(const Uint &d) {
  if (std::holds_alternative<Uint::Nil>(d.v())) {
    return Uint::nil();
  } else if (std::holds_alternative<Uint::D0>(d.v())) {
    const auto &[d0] = std::get<Uint::D0>(d.v());
    return Uint::d0(double_(*d0));
  } else if (std::holds_alternative<Uint::D1>(d.v())) {
    const auto &[d0] = std::get<Uint::D1>(d.v());
    return Uint::d2(double_(*d0));
  } else if (std::holds_alternative<Uint::D2>(d.v())) {
    const auto &[d0] = std::get<Uint::D2>(d.v());
    return Uint::d4(double_(*d0));
  } else if (std::holds_alternative<Uint::D3>(d.v())) {
    const auto &[d0] = std::get<Uint::D3>(d.v());
    return Uint::d6(double_(*d0));
  } else if (std::holds_alternative<Uint::D4>(d.v())) {
    const auto &[d0] = std::get<Uint::D4>(d.v());
    return Uint::d8(double_(*d0));
  } else if (std::holds_alternative<Uint::D5>(d.v())) {
    const auto &[d0] = std::get<Uint::D5>(d.v());
    return Uint::da(double_(*d0));
  } else if (std::holds_alternative<Uint::D6>(d.v())) {
    const auto &[d0] = std::get<Uint::D6>(d.v());
    return Uint::dc(double_(*d0));
  } else if (std::holds_alternative<Uint::D7>(d.v())) {
    const auto &[d0] = std::get<Uint::D7>(d.v());
    return Uint::de(double_(*d0));
  } else if (std::holds_alternative<Uint::D8>(d.v())) {
    const auto &[d0] = std::get<Uint::D8>(d.v());
    return Uint::d0(succ_double(*d0));
  } else if (std::holds_alternative<Uint::D9>(d.v())) {
    const auto &[d0] = std::get<Uint::D9>(d.v());
    return Uint::d2(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Da>(d.v())) {
    const auto &[d0] = std::get<Uint::Da>(d.v());
    return Uint::d4(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Db>(d.v())) {
    const auto &[d0] = std::get<Uint::Db>(d.v());
    return Uint::d6(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Dc>(d.v())) {
    const auto &[d0] = std::get<Uint::Dc>(d.v());
    return Uint::d8(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Dd>(d.v())) {
    const auto &[d0] = std::get<Uint::Dd>(d.v());
    return Uint::da(succ_double(*d0));
  } else if (std::holds_alternative<Uint::De>(d.v())) {
    const auto &[d0] = std::get<Uint::De>(d.v());
    return Uint::dc(succ_double(*d0));
  } else {
    const auto &[d0] = std::get<Uint::Df>(d.v());
    return Uint::de(succ_double(*d0));
  }
}

Uint Little::succ_double(const Uint &d) {
  if (std::holds_alternative<Uint::Nil>(d.v())) {
    return Uint::d1(Uint::nil());
  } else if (std::holds_alternative<Uint::D0>(d.v())) {
    const auto &[d0] = std::get<Uint::D0>(d.v());
    return Uint::d1(double_(*d0));
  } else if (std::holds_alternative<Uint::D1>(d.v())) {
    const auto &[d0] = std::get<Uint::D1>(d.v());
    return Uint::d3(double_(*d0));
  } else if (std::holds_alternative<Uint::D2>(d.v())) {
    const auto &[d0] = std::get<Uint::D2>(d.v());
    return Uint::d5(double_(*d0));
  } else if (std::holds_alternative<Uint::D3>(d.v())) {
    const auto &[d0] = std::get<Uint::D3>(d.v());
    return Uint::d7(double_(*d0));
  } else if (std::holds_alternative<Uint::D4>(d.v())) {
    const auto &[d0] = std::get<Uint::D4>(d.v());
    return Uint::d9(double_(*d0));
  } else if (std::holds_alternative<Uint::D5>(d.v())) {
    const auto &[d0] = std::get<Uint::D5>(d.v());
    return Uint::db(double_(*d0));
  } else if (std::holds_alternative<Uint::D6>(d.v())) {
    const auto &[d0] = std::get<Uint::D6>(d.v());
    return Uint::dd(double_(*d0));
  } else if (std::holds_alternative<Uint::D7>(d.v())) {
    const auto &[d0] = std::get<Uint::D7>(d.v());
    return Uint::df(double_(*d0));
  } else if (std::holds_alternative<Uint::D8>(d.v())) {
    const auto &[d0] = std::get<Uint::D8>(d.v());
    return Uint::d1(succ_double(*d0));
  } else if (std::holds_alternative<Uint::D9>(d.v())) {
    const auto &[d0] = std::get<Uint::D9>(d.v());
    return Uint::d3(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Da>(d.v())) {
    const auto &[d0] = std::get<Uint::Da>(d.v());
    return Uint::d5(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Db>(d.v())) {
    const auto &[d0] = std::get<Uint::Db>(d.v());
    return Uint::d7(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Dc>(d.v())) {
    const auto &[d0] = std::get<Uint::Dc>(d.v());
    return Uint::d9(succ_double(*d0));
  } else if (std::holds_alternative<Uint::Dd>(d.v())) {
    const auto &[d0] = std::get<Uint::Dd>(d.v());
    return Uint::db(succ_double(*d0));
  } else if (std::holds_alternative<Uint::De>(d.v())) {
    const auto &[d0] = std::get<Uint::De>(d.v());
    return Uint::dd(succ_double(*d0));
  } else {
    const auto &[d0] = std::get<Uint::Df>(d.v());
    return Uint::df(succ_double(*d0));
  }
}
} // namespace Hexadecimal
