#pragma once
/// @file
/// Found by Ephyra (round 23). Under `Set Crane Loopify`, a non-tail
/// local fixpoint inside a top-level constant and the same one inside a
/// function (`from_n`).
///
/// Expected: `million = 1000000` and `from_n 1000000 = 1000000`.
///
/// Fixed: `million` overflowed the stack during static initialisation
/// (segfault before `main`).  Translation lowered a local fixpoint's
/// frame machine only in a function's body, as the C++-level Loopify
/// once did, so the constant's initialiser kept the recursive `go_impl`
/// lambda.  A constant's initialiser now lowers its local machines as a
/// function's body does.

#include "crane_fn.h"
#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename A> struct List;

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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
          }
        }()) {}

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
    const List<A> *_self = this;

    // Explicit stack replaces the non-tail recursion of length: _call frames
    // are pending calls, _after frames resume a caller.
    struct _call {
      const List<A> *_self;
    };

    struct _after_length_in_Cons {};

    using _frame = std::variant<_call, _after_length_in_Cons>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<A> *_self = _f._self;
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = 0;
        } else {
          const auto &[_, a1] = std::get<typename List<A>::Cons>(_sv.v());
          _stack.emplace_back(_after_length_in_Cons{});
          _stack.emplace_back(_call{crane_raw(a1)});
        }
      } else {
        auto _f = std::move(std::get<_after_length_in_Cons>(_popped));
        _stack.pop_back();
        _result = (_result + 1);
      }
    }
    return _result;
  }
};

struct ListDef {
  template <typename T1> static List<T1> repeat(const T1 &x, uint64_t n);
};

struct LoopifyConstantLocalFix {
  static uint64_t from_n(uint64_t n);
  static inline const uint64_t million = []() {
    return [&]() {
      auto go = [&](const List<uint64_t> &l) -> List<uint64_t> {
        // Explicit stack replaces the non-tail recursion of go: _call frames
        // are pending calls, _after frames resume a caller.
        struct _call {
          const List<uint64_t> *l;
        };

        struct _after_go_in_Cons {
          uint64_t a0;
        };

        using _frame = std::variant<_call, _after_go_in_Cons>;
        List<uint64_t> _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{&l});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            auto _f = std::move(std::get<_call>(_popped));
            _stack.pop_back();
            const List<uint64_t> &l = *_f.l;
            if (std::holds_alternative<typename List<uint64_t>::Nil>(l.v())) {
              _result = List<uint64_t>::nil();
            } else {
              const auto &[a0, a1] =
                  std::get<typename List<uint64_t>::Cons>(l.v());
              _stack.emplace_back(_after_go_in_Cons{a0});
              _stack.emplace_back(_call{crane_raw(a1)});
            }
          } else {
            auto _f = std::move(std::get<_after_go_in_Cons>(_popped));
            _stack.pop_back();
            uint64_t a0 = _f.a0;
            _result = List<uint64_t>::cons(a0, std::move(_result));
          }
        }
        return _result;
      };
      return go(ListDef::template repeat<uint64_t>(
          UINT64_C(1), Nat::pow(UINT64_C(10), UINT64_C(6))));
    }().length();
  }();
};

template <typename T1> List<T1> ListDef::repeat(const T1 &x, uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<T1>> _root{};
  std::shared_ptr<List<T1>> *_write = nullptr;
  while (true) {
    if (n <= 0) {
      auto _value = List<T1>::nil();
      (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t k = n - 1;
    auto _cell = typename List<T1>::Cons(x, nullptr);
    List<T1> &_node =
        (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                : _root.emplace(std::move(_cell)));
    _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
    n = k;
    continue;
  }
  return std::move(*_root);
}
