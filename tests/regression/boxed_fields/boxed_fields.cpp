#include "boxed_fields.h"

List<BoxedFields::point>
BoxedFields::shift(uint64_t d, const List<BoxedFields::point> &ps) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<BoxedFields::point>> _root{};
  std::shared_ptr<List<BoxedFields::point>> *_write = nullptr;
  const List<BoxedFields::point> *cur_ps = &ps;
  while (const auto *c =
             std::get_if<List<BoxedFields::point>::Cons>(&cur_ps->v())) {
    const auto &[p, rest] = *c;
    const auto &_sv0 = crane::unbox(p);
    const auto &[x, y] = _sv0;
    auto _cell = List<BoxedFields::point>::Cons(point::pt(x + d, y), nullptr);
    List<BoxedFields::point> &_node =
        _write ? *(*_write = std::make_shared<List<BoxedFields::point>>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<BoxedFields::point>::Cons>(_node.v_mut()).l;
    cur_ps = rest.get();
  }
  auto _value = List<BoxedFields::point>::nil();
  (_write ? *(*_write =
                  std::make_shared<List<BoxedFields::point>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
