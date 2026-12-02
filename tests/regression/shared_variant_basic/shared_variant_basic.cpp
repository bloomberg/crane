#include "shared_variant_basic.h"

SharedVariantBasic::tree
SharedVariantBasic::insert(uint64_t k, uint64_t v,
                           const SharedVariantBasic::tree &t) {
  if (crane::holds_alternative<SharedVariantBasic::tree::Leaf>(t.v())) {
    return tree::node(tree::leaf(), k, v, tree::leaf());
  } else {
    const auto &[l, k_, v_, r] =
        crane::get<SharedVariantBasic::tree::Node>(t.v());
    if (k < k_) {
      return tree::node(insert(k, v, *l), k_, v_, *r);
    }
    return k_ < k ? tree::node(*l, k_, v_, insert(k, v, *r))
                  : tree::node(*l, k, v, *r);
  }
}

std::optional<uint64_t>
SharedVariantBasic::find(uint64_t k, const SharedVariantBasic::tree &t) {
  if (crane::holds_alternative<SharedVariantBasic::tree::Leaf>(t.v())) {
    return std::optional<uint64_t>();
  } else {
    const auto &[l, k_, v, r] =
        crane::get<SharedVariantBasic::tree::Node>(t.v());
    if (k < k_) {
      return find(k, *l);
    }
    return k_ < k ? find(k, *r) : std::make_optional<uint64_t>(v);
  }
}

uint64_t SharedVariantBasic::size(const SharedVariantBasic::tree &t) {
  if (crane::holds_alternative<SharedVariantBasic::tree::Leaf>(t.v())) {
    return 0;
  } else {
    const auto &[l, _, _, r] =
        crane::get<SharedVariantBasic::tree::Node>(t.v());
    return 1 + size(*l) + size(*r);
  }
}

List<uint64_t> SharedVariantBasic::bump(const List<uint64_t> &l) {
  return l.template map<uint64_t>([](uint64_t x) { return x + 1; });
}

uint64_t SharedVariantBasic::long_result(uint64_t n) {
  return ListDef::seq(0, n).length();
}

List<uint64_t> ListDef::seq(uint64_t start, uint64_t len) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  crane::shared_box<List<uint64_t>> *_write = nullptr;
  while (len != 0) {
    auto _cell = List<uint64_t>::Cons(start, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = crane::shared_box<List<uint64_t>>::make(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &crane::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    --len;
    ++start;
    continue;
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write =
                  crane::shared_box<List<uint64_t>>::make(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
