#pragma once
/// @file
/// Found by Ephyra (round 23). Under `Set Crane Loopify`, a non-tail local
/// fixpoint inside a top-level constant and the same one inside a function
/// (`from_n`).
///
/// Expected: `million = 1000000` and `from_n 1000000 = 1000000`.
///
/// Fixed: `million` overflowed the stack during static initialisation (segfault
/// before `main`). Translation lowered a local fixpoint's frame machine only in
/// a function's body, as the C++-level Loopify once did, so the constant's
/// initialiser kept the recursive `go_impl` lambda. A constant's initialiser
/// now lowers its local machines as a function's body does.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct Nat {
  static uint64_t pow(uint64_t n, uint64_t m);
};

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

struct LoopifyConstantLocalFix {
  static uint64_t from_n(uint64_t n);
  static inline const uint64_t million = []() {
    return [&]() {
      auto go = [&](const List<uint64_t> &l) -> List<uint64_t> {
        // Explicit stack for the non-tail recursion of go.
        struct _call {
          const List<uint64_t> *l;
        };

        struct _after_go {
          uint64_t x;
        };

        using _frame = std::variant<_call, _after_go>;
        List<uint64_t> _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{&l});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            auto [l_ptr] = std::move(std::get<_call>(_popped));
            _stack.pop_back();
            const List<uint64_t> &l = *l_ptr;
            if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
              _result = List<uint64_t>::nil();
            } else {
              const auto &[x, rest] = std::get<List<uint64_t>::Cons>(l.v());
              _stack.emplace_back(_after_go{x});
              _stack.emplace_back(_call{rest.get()});
            }
          } else {
            auto [x] = std::move(std::get<_after_go>(_popped));
            _stack.pop_back();
            _result = List<uint64_t>::cons(x, std::move(_result));
          }
        }
        return _result;
      };
      return go(ListDef::repeat<uint64_t>(UINT64_C(1), Nat::pow(10, 6)));
    }().length();
  }();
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
