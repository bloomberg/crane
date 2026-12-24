#include "loopify_shared_field_kept_and_captured.h"

LoopifySharedFieldKeptAndCaptured::d LoopifySharedFieldKeptAndCaptured::f(
    const LoopifySharedFieldKeptAndCaptured::d &t0) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifySharedFieldKeptAndCaptured::d> _root{};
  crane::shared_box<LoopifySharedFieldKeptAndCaptured::d> *_write = nullptr;
  const LoopifySharedFieldKeptAndCaptured::d *cur_t0 = &t0;
  while (
      const auto *k =
          crane::get_if<LoopifySharedFieldKeptAndCaptured::d::K3>(&cur_t0->v())) {
    const auto &[a, b, _] = *k;
    const List<LoopifySharedFieldKeptAndCaptured::d> &a_value = *a;
    auto _cell = LoopifySharedFieldKeptAndCaptured::d::K3(
        crane::shared_box<List<d>>::make(a_value), nullptr,
        [=, a_value = a_value](uint64_t n) { return n + a_value.length(); });
    LoopifySharedFieldKeptAndCaptured::d &_node = _write
        ? *(*_write =
                crane::shared_box<LoopifySharedFieldKeptAndCaptured::d>::make(
                    std::move(_cell)))
        : _root.emplace(std::move(_cell));
    _write =
        &crane::get<LoopifySharedFieldKeptAndCaptured::d::K3>(_node.v_mut()).a1;
    cur_t0 = b.get();
  }
  auto _value = d::k0();
  (
      _write ? *(*_write = crane::shared_box<
                     LoopifySharedFieldKeptAndCaptured::d>::make(
                     std::move(_value)))
             : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
