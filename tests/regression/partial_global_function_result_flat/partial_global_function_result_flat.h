#pragma once
/// @file
/// Crane bug: `nth_or nil`, a global applied to one of its three arguments,
/// mapped over a list whose element type the context fixes as
/// `nat -> (nat -> bool) -> (nat -> bool)` (the result goes through `hd` to
/// `twice`). `map`'s element type is spelled curried,
/// `crane::fn<crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)>`, but the
/// eta-expansion of the partial application returns a closure of `_x0` taking
/// the two remaining arguments flat (`_x1, _x2`), so `map`'s `is_invocable_r`
/// constraint fails: "no matching member function for call to 'map'". The IR
/// check does not flag it. The same eta-expansion with one missing argument,
/// `hd_or (nth_or nil 0) []` given to `twice`, gives correct C++ but trips the
/// IR check ("argument, regroup"). Found by cranefuzz (round 49, FZ_GMP mode,
/// seed 49001, and the IR variant in FZ_X=0, seed 49009; not GMP-specific).
/// Expected: compiles; `t = 1`.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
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

  /// Head and tail.
  A hd(A default_) const {
    if (std::holds_alternative<Nil>(this->v())) {
      return default_;
    }
    const auto &[x, _] = std::get<Cons>(this->v());
    return x;
  }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &>
  List<T1> map(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      auto _cell = typename List<T1>::Cons(f(a), nullptr);
      List<T1> &_node =
          _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
      cur = l0.get();
    }
    auto _value = List<T1>::nil();
    (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct ListDef {
  template <typename A> static A nth(uint64_t n, const List<A> &l, A default_);
};

struct PartialGlobalFunctionResultFlat {
  template <typename A> static A nth_or(const List<A> &l, uint64_t n, A d) {
    return ListDef::nth<A>(n, l, std::move(d));
  }

  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A> &&
             std::is_invocable_r_v<A, F &, const A &>
  static A twice(F &&f, const A &x) {
    return f(f(x));
  }

  static inline const uint64_t t = []() {
    return []() -> uint64_t {
      // Built on the first call and immortal: every thread reads it without
      // touching its counts.
      static const auto twice_1 =
          crane::immortal(twice<crane::fn<bool(uint64_t)>>(
              List<uint64_t>::cons(0, List<uint64_t>::nil())
                  .template map<crane::fn<
                      crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)>>(
                      []() {
                        auto _pa0 = List<crane::fn<bool(uint64_t)>>::nil();
                        return [=](uint64_t _x0) {
                          return [=](crane::fn<bool(uint64_t)> _x1) {
                            return [=](uint64_t _x2) -> bool {
                              return nth_or<crane::fn<bool(uint64_t)>>(
                                  _pa0, _x0, std::move(_x1))(_x2);
                            };
                          };
                        };
                      }())
                  .hd([](crane::fn<bool(uint64_t)> f) { return f; }),
              [](uint64_t) { return true; }));
      if (twice_1(UINT64_C(5))) {
        return 1;
      } else {
        return 2;
      }
    }();
  }();

  template <typename A> static A hd_or(A d, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return d;
    }
    const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
    return x;
  }

  static inline const uint64_t t2 = []() {
    return []() -> uint64_t {
      // Built on the first call and immortal: every thread reads it without
      // touching its counts.
      static const auto twice_1 = crane::immortal(twice<
          crane::fn<bool(uint64_t)>>(
          hd_or<crane::fn<crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)>>(
              []() {
                auto _pa0 = List<crane::fn<bool(uint64_t)>>::nil();
                return [=](crane::fn<bool(uint64_t)> _x0)
                    -> crane::fn<bool(uint64_t)> {
                  return nth_or<crane::fn<bool(uint64_t)>>(_pa0, 0,
                                                           std::move(_x0));
                };
              }(),
              List<crane::fn<
                  crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)>>::nil()),
          [](uint64_t) { return true; }));
      if (twice_1(UINT64_C(5))) {
        return 1;
      } else {
        return 2;
      }
    }();
  }();
};

template <typename A> A ListDef::nth(uint64_t n, const List<A> &l, A default_) {
  if (n == 0) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    }
    const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
    return x;
  } else {
    uint64_t m = n - 1;
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    }
    const auto &[_, l_] = std::get<typename List<A>::Cons>(l.v());
    return nth<A>(m, *l_, std::move(default_));
  }
}
