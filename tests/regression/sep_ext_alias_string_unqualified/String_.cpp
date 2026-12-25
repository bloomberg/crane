#include "String_.h"
#include <atomic>
#include <cstddef>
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

uint64_t String::length() const {
  std::size_t _pending = 0;
  const String *cur = this;
  while (const auto *s = std::get_if<String::String0>(&cur->v())) {
    const auto &[_, s_] = *s;
    ++_pending;
    cur = s_.get();
  }
  return _pending;
}
} // namespace String
