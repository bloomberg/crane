#include "loopify_tree_paths.h"

List<List<uint64_t>>
LoopifyTreePaths::map_cons(uint64_t x, const List<List<uint64_t>> &ll) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<List<uint64_t>>> _root{};
  std::shared_ptr<List<List<uint64_t>>> *_write = nullptr;
  const List<List<uint64_t>> *cur_ll = &ll;
  while (const auto *c =
             std::get_if<List<List<uint64_t>>::Cons>(&cur_ll->v())) {
    const auto &[l, rest] = *c;
    auto _cell =
        List<List<uint64_t>>::Cons(List<uint64_t>::cons(x, l), nullptr);
    List<List<uint64_t>> &_node =
        _write ? *(*_write =
                       std::make_shared<List<List<uint64_t>>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<List<uint64_t>>::Cons>(_node.v_mut()).l;
    cur_ll = rest.get();
  }
  auto _value = List<List<uint64_t>>::nil();
  (_write ? *(*_write =
                  std::make_shared<List<List<uint64_t>>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
