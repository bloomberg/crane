#pragma once
/// @file
/// Contributed by Laurent Théry (INRIA); Adapted to Coq V8 by the Coq
/// Development Team.

#include "crane_fn.h"
#include <atomic>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <utility>
#include <variant>

#include "Ascii.h"

namespace String {
/// Implementation of string as list of ascii characters.
struct String {
  // TYPES
  struct EmptyString {};

  struct String0 {
    Ascii::Ascii a0;
    std::shared_ptr<String> a1;
  };

  using variant_t = std::variant<EmptyString, String0>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  String() {}

  explicit String(EmptyString _v) : v_(_v) {}

  explicit String(String0 _v) : v_(std::move(_v)) {}

  static String emptystring() { return String(EmptyString{}); }

  static String string0(Ascii::Ascii a0, crane::shared_child_slot<String> a1) {
    return String(String0{std::move(a0), a1.take()});
  }

  static String of(std::initializer_list<Ascii::Ascii> xs) {
    String l = String::emptystring();
    for (auto &x : std::views::reverse(xs)) {
      l = String::string0(x, std::move(l));
    }
    return l;
  }

  // MANIPULATORS
  ~String() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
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

  String(const String &) = default;
  String &operator=(const String &) = default;
  String(String &&) = default;
  String &operator=(String &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  String append(String s2) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<String> _root{};
    std::shared_ptr<String> *_write = nullptr;
    const String *cur = this;
    while (const auto *s = std::get_if<String0>(&cur->v())) {
      const auto &[c, s1_] = *s;
      auto _cell = String0(c, nullptr);
      String &_node =
          _write ? *(*_write = std::make_shared<String>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<String0>(_node.v_mut()).a1;
      cur = s1_.get();
    }
    auto _value = std::move(s2);
    (_write ? *(*_write = std::make_shared<String>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};
} // namespace String
