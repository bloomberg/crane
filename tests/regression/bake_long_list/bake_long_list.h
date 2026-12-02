#pragma once
/// @file
/// Found by Ephyra (round 19). `Crane Bake` of a long list (30000 cells) under
/// `Set Crane Loopify`. The list is baked and read back at static
/// initialisation; `count = 30000`.
///
/// Fixed: the program crashed before `main` with a stack overflow in
/// `crane::bake::reader::get`: the reader decoded a generated inductive node by
/// node recursively (`get<List<bool>>` -\> `get_fields<Cons>` -\>
/// `get<std::shared_ptr<List<bool>>>` -\> ...), one group of frames per cell,
/// and the writer recursed the same way. Both now walk the fields of a node
/// that hold a node of its own type with an explicit stack, for any
/// self-recursive inductive and whichever field holds the spine.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

#include "crane_bake.h"
extern const crane::bake::image crane_baked_flags_86057f5c044b;

/// Polymorphic lists and some operations
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  /// filter
  template <typename F0> List<A> filter(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<A>::nil();
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, l0] = std::get<typename List<A>::Cons>(_sv.v());
        if (f(x)) {
          auto _cell = typename List<A>::Cons(x, nullptr);
          List<A> &_node =
              _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
          cur = l0.get();
          continue;
        }
        cur = l0.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }
};

struct ListDef {
  template <typename A> static List<A> repeat(const A &x, uint64_t n);
};

struct BakeLongList {
  static inline const List<bool> flags =
      crane::bake::read<List<bool>>(crane_baked_flags_86057f5c044b);
  static inline const uint64_t count =
      flags.filter([](bool b) { return b; }).length();
};

template <typename A> List<A> ListDef::repeat(const A &x, uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<A>> _root{};
  std::shared_ptr<List<A>> *_write = nullptr;
  while (n != 0) {
    auto _cell = typename List<A>::Cons(x, nullptr);
    List<A> &_node =
        _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
    --n;
    continue;
  }
  auto _value = List<A>::nil();
  (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
