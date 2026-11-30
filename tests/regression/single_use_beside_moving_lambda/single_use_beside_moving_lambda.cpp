#include "single_use_beside_moving_lambda.h"

uint64_t SingleUseBesideMovingLambda::obs(bool v) {
  if (v) {
    return 1;
  }
  return 0;
}

uint64_t SingleUseBesideMovingLambda::obs_list(const List<bool> &l) {
  return l.template fold_left<uint64_t>(
      [](uint64_t s, bool v) { return s * 7 + obs(v); },
      UINT64_C(0));
}

uint64_t SingleUseBesideMovingLambda::count(uint64_t k) {
  std::shared_ptr<std::valarray<bool>> a =
      std::make_shared<std::valarray<bool>>(true, 3uz);
  List<bool> l = ST::template array_to_list<bool, bool>(std::as_const(*a));
  return ST::template for_each_with<uint64_t, uint64_t>(
      ListDef::seq(UINT64_C(0), UINT64_C(3)),
      std::sub_sat(obs_list(std::move(l)), k),
      [=, a = std::move(a)](uint64_t s, uint64_t j) {
        bool v = std::as_const(*a)[j];
        return s + obs(v);
      });
}

List<uint64_t> ListDef::seq(uint64_t start, uint64_t len) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  while (true) {
    if (len <= 0) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t len0 = len - 1;
    auto _cell = typename List<uint64_t>::Cons(start, nullptr);
    List<uint64_t> &_node = (
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell)));
    _write = &std::get<typename List<uint64_t>::Cons>(_node.v_mut()).l;
    len = len0;
    start = (start + 1);
    continue;
  }
  return std::move(*_root);
}
