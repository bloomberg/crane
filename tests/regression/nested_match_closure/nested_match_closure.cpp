#include "nested_match_closure.h"

uint64_t NestedMatchClosure::tree_sum(const NestedMatchClosure::tree &t) {
  if (std::holds_alternative<NestedMatchClosure::tree::Leaf>(t.v())) {
    return 0;
  } else {
    const auto &[l, v, r] = std::get<NestedMatchClosure::tree::Node>(t.v());
    return tree_sum(*l) + v + tree_sum(*r);
  }
}

std::optional<crane::fn<uint64_t(uint64_t)>>
NestedMatchClosure::make_combiner(const NestedMatchClosure::tree &t) {
  if (std::holds_alternative<NestedMatchClosure::tree::Leaf>(t.v())) {
    return std::optional<crane::fn<uint64_t(uint64_t)>>();
  } else {
    const auto &[l, outer_val, _] =
        std::get<NestedMatchClosure::tree::Node>(t.v());
    const NestedMatchClosure::tree &l_value = *l;
    if (std::holds_alternative<NestedMatchClosure::tree::Leaf>(l_value.v())) {
      return std::make_optional<crane::fn<uint64_t(uint64_t)>>(
          crane::fn<uint64_t(uint64_t)>(
              [=](uint64_t x) { return outer_val + x; }));
    } else {
      const auto &[_, inner_val, _] =
          std::get<NestedMatchClosure::tree::Node>(l_value.v());
      uint64_t combined = outer_val + inner_val;
      auto go_impl = [=](auto &_self_go, uint64_t x) -> uint64_t {
        if (x == 0) {
          return combined;
        }
        uint64_t x_ = x - 1;
        return _self_go(_self_go, x_) + 1;
      };
      auto go = [=, go_impl = std::move(go_impl)](uint64_t x) -> uint64_t {
        return go_impl(go_impl, x);
      };
      return std::make_optional<crane::fn<uint64_t(uint64_t)>>(std::move(go));
    }
  }
}

std::optional<crane::fn<uint64_t(uint64_t)>>
NestedMatchClosure::make_deep_combiner(const NestedMatchClosure::tree &t) {
  if (std::holds_alternative<NestedMatchClosure::tree::Leaf>(t.v())) {
    return std::optional<crane::fn<uint64_t(uint64_t)>>();
  } else {
    const auto &[l1, v1, _] = std::get<NestedMatchClosure::tree::Node>(t.v());
    const NestedMatchClosure::tree &l1_value = *l1;
    if (std::holds_alternative<NestedMatchClosure::tree::Leaf>(l1_value.v())) {
      return std::optional<crane::fn<uint64_t(uint64_t)>>();
    } else {
      const auto &[l2, v2, _] =
          std::get<NestedMatchClosure::tree::Node>(l1_value.v());
      const NestedMatchClosure::tree &l2_value = *l2;
      if (std::holds_alternative<NestedMatchClosure::tree::Leaf>(l2_value.v())) {
        return std::optional<crane::fn<uint64_t(uint64_t)>>();
      } else {
        const auto &[_, v3, _] =
            std::get<NestedMatchClosure::tree::Node>(l2_value.v());
        uint64_t total = v1 + v2 + v3;
        auto go_impl = [=](auto &_self_go, uint64_t x) -> uint64_t {
          if (x == 0) {
            return total;
          }
          uint64_t x_ = x - 1;
          return _self_go(_self_go, x_) + 1;
        };
        auto go = [=, go_impl = std::move(go_impl)](uint64_t x) -> uint64_t {
          return go_impl(go_impl, x);
        };
        return std::make_optional<crane::fn<uint64_t(uint64_t)>>(std::move(go));
      }
    }
  }
}

std::optional<crane::fn<uint64_t(uint64_t)>>
NestedMatchClosure::make_param_combiner(const NestedMatchClosure::tree &t,
                                        uint64_t base) {
  if (std::holds_alternative<NestedMatchClosure::tree::Leaf>(t.v())) {
    return std::optional<crane::fn<uint64_t(uint64_t)>>();
  } else {
    const auto &[l, val, r] = std::get<NestedMatchClosure::tree::Node>(t.v());
    const NestedMatchClosure::tree &l_value = *l;
    const NestedMatchClosure::tree &r_value = *r;
    auto go_impl =
        [=, l_value = l_value, r_value = r_value](auto &_self_go,
                                                  uint64_t x) -> uint64_t {
          if (x == 0) {
            return base + val + tree_sum(l_value) + tree_sum(r_value);
          }
          uint64_t x_ = x - 1;
          return _self_go(_self_go, x_) + 1;
        };
    auto go = [=, go_impl = std::move(go_impl)](uint64_t x) -> uint64_t {
      return go_impl(go_impl, x);
    };
    return std::make_optional<crane::fn<uint64_t(uint64_t)>>(std::move(go));
  }
}
