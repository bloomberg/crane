#include "loopify_local_cofix.h"

List<uint64_t> LoopifyLocalCofix::take(uint64_t n,
                                       const LoopifyLocalCofix::stream &s) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  LoopifyLocalCofix::stream cur_s = s;
  while (n != 0) {
    uint64_t m = n - 1;
    const auto &[x, t] = std::get<LoopifyLocalCofix::stream::Cons>(cur_s.v());
    auto _cell = List<uint64_t>::Cons(x, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    cur_s = t;
    n = m;
    continue;
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

LoopifyLocalCofix::stream LoopifyLocalCofix::from_list(List<uint64_t> l) {
  auto go_impl =
      [=, l = std::move(l)](auto &_self_go,
                            uint64_t n) -> LoopifyLocalCofix::stream {
        return stream::lazy_(
            [=, l = l]() mutable -> LoopifyLocalCofix::stream::Cons {
              return {l.length() + n, _self_go(_self_go, n + 1)};
            });
      };
  uint64_t n0 = 0;
  return go_impl(go_impl, n0);
}
