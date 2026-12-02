#pragma once
/// @file

#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

#include "Datatypes.h"

namespace ListDef {
template <typename A, typename B, typename F0>
  requires std::is_invocable_r_v<B, F0 &, const A &>
Datatypes::List<B> map(F0 &&f, const Datatypes::List<A> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<Datatypes::List<B>> _root{};
  std::shared_ptr<Datatypes::List<B>> *_write = nullptr;
  const Datatypes::List<A> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<typename Datatypes::List<A>::Nil>(cur_l->v())) {
      auto _value = Datatypes::List<B>::nil();
      (_write ? *(*_write =
                      std::make_shared<Datatypes::List<B>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[a, l0] =
          std::get<typename Datatypes::List<A>::Cons>(cur_l->v());
      auto _cell = typename Datatypes::List<B>::Cons(f(a), nullptr);
      Datatypes::List<B> &_node =
          _write ? *(*_write =
                         std::make_shared<Datatypes::List<B>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename Datatypes::List<B>::Cons>(_node.v_mut()).l;
      cur_l = l0.get();
      continue;
    }
  }
  return std::move(*_root);
}
} // namespace ListDef
