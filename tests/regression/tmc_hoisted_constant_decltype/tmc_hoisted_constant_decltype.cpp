#include "tmc_hoisted_constant_decltype.h"

TmcHoistedConstantDecltype::mterm
TmcHoistedConstantDecltype::g(const List<bool> &l) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto k = crane::immortal(mterm::mlit(0));
  static const auto k_1 = crane::immortal(
      mlist::mcons(mterm::mlit(0),
                   mlist::mcons(mterm::mlit(0), mlist::mnil())));
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<TmcHoistedConstantDecltype::mterm> _root{};
  crane::shared_box<TmcHoistedConstantDecltype::mterm> *_write = nullptr;
  const List<bool> *cur_l = &l;
  while (const auto *c = crane::get_if<List<bool>::Cons>(&cur_l->v())) {
    const auto &[_, r] = *c;
    auto _cell = TmcHoistedConstantDecltype::mterm::MAdd(
        nullptr,
        crane::shared_box<TmcHoistedConstantDecltype::mlist>::make(k_1));
    TmcHoistedConstantDecltype::mterm &_node = _write
        ? *(*_write =
                crane::shared_box<TmcHoistedConstantDecltype::mterm>::make(
                    std::move(_cell)))
        : _root.emplace(std::move(_cell));
    _write =
        &crane::get<TmcHoistedConstantDecltype::mterm::MAdd>(_node.v_mut()).a0;
    cur_l = r.get();
  }
  auto _value = k;
  (_write ? *(*_write =
                  crane::shared_box<TmcHoistedConstantDecltype::mterm>::make(
                      std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
