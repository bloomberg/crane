#include "cps_continuation_copy.h"

uint64_t CpsContinuationCopy::sumk(const List<uint64_t> &l,
                                   const crane::fn<uint64_t(uint64_t)> &k) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  crane::fn<uint64_t(uint64_t)> _loop_k = k;
  const List<uint64_t> *_loop_l = &l;
  while (true) {
    if (std::holds_alternative<typename List<uint64_t>::Nil>(_loop_l->v())) {
      return _loop_k(UINT64_C(0));
    } else {
      const auto &[a0, a1] =
          std::get<typename List<uint64_t>::Cons>(_loop_l->v());
      const List<uint64_t> &a1_value = *a1;
      _loop_k = [=](uint64_t s) { return _loop_k(a0 + s); };
      _loop_l = &a1_value;
    }
  }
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
