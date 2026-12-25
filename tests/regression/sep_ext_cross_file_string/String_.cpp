#include "String_.h"
#include <atomic>
#include <optional>
#include <ranges>

#include "Ascii.h"

namespace String {
String String::of(std::initializer_list<Ascii::Ascii> xs) {
  String l = String::emptystring();
  for (auto &x : std::views::reverse(xs)) {
    l = String::string0(x, std::move(l));
  }
  return l;
}

String::~String() {
  // Release the children this node alone owns in a loop, not recursively, so a
  // deep value cannot overflow the stack.
  auto _next = [&](variant_t &_v) -> std::shared_ptr<String> {
    if (auto *_alt = std::get_if<String0>(&_v)) {
      if (_alt->a1 && _alt->a1.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a1);
      }
    }
    return nullptr;
  };
  std::shared_ptr<String> _cur = _next(v_mut());
  while (_cur) {
    _cur = _next(_cur->v_mut());
  }
}

String String::append(String s2) const {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<String> _root{};
  std::shared_ptr<String> *_write = nullptr;
  const String *cur = this;
  while (const auto *s = std::get_if<String::String0>(&cur->v())) {
    const auto &[c, s1_] = *s;
    auto _cell = String::String0(c, nullptr);
    String &_node =
        _write ? *(*_write = std::make_shared<String>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<String::String0>(_node.v_mut()).a1;
    cur = s1_.get();
  }
  auto _value = std::move(s2);
  (_write ? *(*_write = std::make_shared<String>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
} // namespace String
