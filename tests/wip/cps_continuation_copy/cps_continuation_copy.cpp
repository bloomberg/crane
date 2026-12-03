#include "cps_continuation_copy.h"

uint64_t CpsContinuationCopy::sumk(const List<uint64_t> &l,
                                   const crane::fn<uint64_t(uint64_t)> &k) {
  crane::fn<uint64_t(uint64_t)> cur_k = k;
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, r] = *c;
    cur_k = [=](uint64_t s) { return cur_k(x + s); };
    cur_l = r.get();
  }
  return cur_k(UINT64_C(0));
}

List<uint64_t> ListDef::seq(uint64_t start, uint64_t len) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  while (len != 0) {
    auto _cell = List<uint64_t>::Cons(start, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    --len;
    ++start;
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
