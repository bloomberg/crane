#include "loopify_adopted_fix_alias_result.h"

std::optional<uint64_t>
LoopifyAdoptedFixAliasResult::add_opt(std::optional<uint64_t> a,
                                      std::optional<uint64_t> b) {
  if (a.has_value()) {
    const uint64_t &x = *a;
    return b.has_value() ? std::make_optional<uint64_t>(x + *b)
                         : std::make_optional<uint64_t>(x);
  }
  if (b.has_value()) {
    const uint64_t &x = *b;
    return std::make_optional<uint64_t>(x);
  }
  return std::optional<uint64_t>();
}

uint64_t LoopifyAdoptedFixAliasResult::sum(
    const List<std::pair<uint64_t, uint64_t>> &m) {
  return m.template fold_left<uint64_t>(
      [](uint64_t acc, std::pair<uint64_t, uint64_t> p) {
        return acc + p.second;
      },
      UINT64_C(0));
}

LoopifyAdoptedFixAliasResult::t<uint64_t>
LoopifyAdoptedFixAliasResult::keys(uint64_t n, uint64_t i, uint64_t step) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyAdoptedFixAliasResult::t<uint64_t>> _root{};
  std::shared_ptr<LoopifyAdoptedFixAliasResult::t<uint64_t>> *_write = nullptr;
  while (n != 0) {
    auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(
        std::make_pair(i * step, i), nullptr);
    LoopifyAdoptedFixAliasResult::t<uint64_t> &_node = _write
        ? *(*_write =
                std::make_shared<LoopifyAdoptedFixAliasResult::t<uint64_t>>(
                    std::move(_cell)))
        : _root.emplace(std::move(_cell));
    _write =
        &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
    ++i;
    --n;
    continue;
  }
  auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
  (_write ? *(*_write =
                  std::make_shared<LoopifyAdoptedFixAliasResult::t<uint64_t>>(
                      std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

LoopifyAdoptedFixAliasResult::t<uint64_t>
LoopifyAdoptedFixAliasResult::merged(uint64_t n) {
  return map2<uint64_t, uint64_t, uint64_t>(add_opt, keys(n, 0, 2),
                                            keys(n, 0, 3));
}
