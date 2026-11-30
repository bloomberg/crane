#include "let_fix_wrapper_moves_invariant_array.h"

uint64_t LetFixWrapperMovesInvariantArray::obs_t(uint64_t v) {
  return v % 1000;
}

uint64_t LetFixWrapperMovesInvariantArray::obs_list(const List<uint64_t> &l) {
  return l.template fold_left<uint64_t>(
      [](uint64_t s, uint64_t v) {
        auto _once1 = s * 7 + obs_t(v);
        return _once1 % UINT64_C(1000);
      },
      UINT64_C(0));
}

std::shared_ptr<std::vector<uint64_t>>
LetFixWrapperMovesInvariantArray::mk_arr(uint64_t v) {
  return std::make_shared<std::vector<uint64_t>>(3uz, v);
}

std::shared_ptr<std::vector<uint64_t>>
LetFixWrapperMovesInvariantArray::pick_arr(
    bool b, std::shared_ptr<std::vector<uint64_t>> x,
    std::shared_ptr<std::vector<uint64_t>> y) {
  if (b) {
    return x;
  }
  return y;
}

std::shared_ptr<std::vector<uint64_t>>
LetFixWrapperMovesInvariantArray::mk_empty() {
  return std::make_shared<std::vector<uint64_t>>();
}

std::shared_ptr<std::vector<uint64_t>>
LetFixWrapperMovesInvariantArray::mk_of_list(const List<uint64_t> &xs) {
  if (std::holds_alternative<typename List<uint64_t>::Nil>(xs.v())) {
    return std::make_shared<std::vector<uint64_t>>();
  } else {
    const auto &[a0, a1] = std::get<typename List<uint64_t>::Cons>(xs.v());
    std::shared_ptr<std::vector<uint64_t>> arr =
        std::make_shared<std::vector<uint64_t>>(
            static_cast<std::size_t>(a1->length_onto(UINT64_C(1))), a0);
    ST::template write_from<uint64_t, uint64_t>(*arr, UINT64_C(1), *a1);
    return arr;
  }
}

uint64_t LetFixWrapperMovesInvariantArray::st_1() {
  std::shared_ptr<std::vector<uint64_t>> a0 =
      std::make_shared<std::vector<uint64_t>>(3uz, UINT64_C(7));
  auto h1_impl = [](auto &_self_h1, uint64_t k2, uint64_t acc3,
                    std::shared_ptr<std::vector<uint64_t>> q4) -> uint64_t {
    if (k2 <= 0) {
      return acc3;
    } else {
      uint64_t km5 = k2 - 1;
      uint64_t _x1 = ST::template for_each_with<uint64_t, uint64_t>(
          ListDef::seq(UINT64_C(0), UINT64_C(4)), std::min(km5, UINT64_C(3)),
          [=](uint64_t s7, uint64_t j6) {
            uint64_t v9 = std::as_const(*q4)[j6 % 3];
            auto _once1 = s7 * 5 + obs_t(v9);
            return _once1 % UINT64_C(1000);
          });
      auto _once2 = acc3 * 2;
      auto _once3 = UINT64_C(3) + _once2 % UINT64_C(97);
      uint64_t w10 =
          _self_h1(_self_h1, km5, _once3 % UINT64_C(1000), std::move(q4));
      auto _once4 = w10 + std::sub_sat(acc3, km5);
      return _once4 % UINT64_C(1000);
    }
  };
  auto h1 = [&](uint64_t k2,
                uint64_t acc3) -> uint64_t {
    return h1_impl(h1_impl, k2, acc3, std::move(a0));
  };
  uint64_t y11 = h1(UINT64_C(5), UINT64_C(0));
  uint64_t y12 = h1(UINT64_C(2), y11);
  uint64_t z13 = [&]() -> uint64_t {
    if (std::sub_sat(UINT64_C(0), y12) % 3 == (y11 + y12) % 1000 % 3) {
      std::shared_ptr<std::vector<uint64_t>> _x1 =
          []() { return std::make_shared<std::vector<uint64_t>>(); }();
      ST::template for_each_with<uint64_t, std::monostate>(
          ListDef::seq(UINT64_C(0), UINT64_C(3)), std::monostate{},
          [=](std::monostate, uint64_t j16) {
            (*a0)[j16 % 3] = j16;
            return std::monostate{};
          });
      ST::template for_each_with<uint64_t, std::monostate>(
          ListDef::seq(UINT64_C(0), UINT64_C(0)), std::monostate{},
          [=, a0 = std::move(a0)](std::monostate, uint64_t j17) {
            (*a0)[j17 % 3] = UINT64_C(2);
            return std::monostate{};
          });
      return y11;
    }
    auto _once5 = y11 + y12;
    return std::min(_once5 % UINT64_C(1000), y12);
  }();
  auto _once6 = z13 + z13;
  uint64_t _lc2_x = _once6 % UINT64_C(1000);
  List<uint64_t> _lc2_xs =
      List<uint64_t>::cons(y11, List<uint64_t>::cons(std::min(UINT64_C(0), y11),
                                                     List<uint64_t>::nil()));
  std::shared_ptr<std::vector<uint64_t>> _lc2_arr =
      std::make_shared<std::vector<uint64_t>>(
          static_cast<std::size_t>(_lc2_xs.length_onto(UINT64_C(1))), _lc2_x);
  ST::template write_from<uint64_t, uint64_t>(*_lc2_arr, UINT64_C(1),
                                              std::move(_lc2_xs));
  std::shared_ptr<std::vector<uint64_t>> _x1 = std::move(_lc2_arr);
  auto _once7 = z13 + 1;
  auto _once8 = z13 + 5;
  return std::sub_sat<uint64_t>(_once8 % UINT64_C(1000),
                                _once7 % UINT64_C(1000));
}

List<uint64_t> ListDef::seq(uint64_t start, uint64_t len) {
  if (len <= 0) {
    return List<uint64_t>::nil();
  }
  uint64_t len0 = len - 1;
  return List<uint64_t>::cons(start, ListDef::seq((start + 1), len0));
}
