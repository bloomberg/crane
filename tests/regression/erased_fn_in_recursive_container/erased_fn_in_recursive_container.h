#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }
};

/// The payload of a recursive polymorphic container is erased to `std::any` on
/// the way in, but the read back at `option (nat -> nat)` is spelled as a plain
/// functional cast rather than an unerasing one: "no matching conversion for
/// functional-style cast from 'const std::function\<std::any (std::any)\>' to
/// 'std::function\<Nat (Nat)\>'". The same payload in a non-recursive container
/// round-trips correctly.
struct ErasedFnInRecursiveContainer {
  template <typename A> struct rose {
    // TYPES
    struct Node {
      A a0;
      std::shared_ptr<List<rose<A>>> a1;
    };

    using variant_t = std::variant<Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    rose() {}

    explicit rose(Node _v) : v_(std::move(_v)) {}

    static rose<A> node(A a0, List<rose<A>> a1) {
      return rose<A>(
          Node{std::move(a0), std::make_shared<List<rose<A>>>(std::move(a1))});
    }

    // MANIPULATORS
    ~rose() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<std::shared_ptr<rose<A>>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a1.get();
            while (
                std::holds_alternative<typename List<rose<A>>::Cons>(_lp->v())) {
              auto &_lc = std::get<typename List<rose<A>>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<rose<A>>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
              } else {
                break;
              }
            }
            _alt->a1.reset();
          }
        }
      };
      _drain(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (_cur.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          _drain(_cur->v_mut());
        }
      }
    }

    rose(const rose &) = default;
    rose &operator=(const rose &) = default;
    rose(rose &&) = default;
    rose &operator=(rose &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F0>
  static P rose_rect(F0 &&f, const rose<A> &r) {
    const auto &[a, l] = std::get<typename rose<A>::Node>(r.v());
    return f(a, *l);
  }

  template <typename A, typename P, typename F0>
  static P rose_rec(F0 &&f, const rose<A> &r) {
    return rose_rect<A, P>(f, r);
  }

  template <typename A> static uint64_t size(const rose<A> &x) {
    const auto &[_, l] = std::get<typename rose<A>::Node>(x.v());
    const List<rose<A>> &l_value = *l;
    return l_value.template fold_left<uint64_t>(
        [](uint64_t a, const rose<A> &y) { return a + size<A>(y); },
        UINT64_C(0)) +
           1;
  }

  static inline const uint64_t run = size<
      std::optional<crane::fn<uint64_t(uint64_t)>>>(rose<
      std::optional<crane::fn<uint64_t(uint64_t)>>>::node(
      std::make_optional<crane::fn<uint64_t(uint64_t)>>(
          crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x; })),
      List<rose<std::optional<crane::fn<uint64_t(uint64_t)>>>>::cons(
          rose<std::optional<crane::fn<uint64_t(uint64_t)>>>::node(
              std::optional<crane::fn<uint64_t(uint64_t)>>(),
              List<rose<std::optional<crane::fn<uint64_t(uint64_t)>>>>::nil()),
          List<rose<std::optional<crane::fn<uint64_t(uint64_t)>>>>::nil())));
};
