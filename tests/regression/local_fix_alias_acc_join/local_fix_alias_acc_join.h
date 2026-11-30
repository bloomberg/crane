#pragma once
/// @file
/// Found by Ephyra round 25. Variant of round 15's
/// `local_fix_alias_function_result`: a local fixpoint whose result is a
/// function type ending in a function-type alias (`nat -> st nat`, with
/// `st A := nat -> A * nat`) and whose accumulator has that type, passed on
/// through an `if` that joins a lambda with the accumulator. The generated
/// C++ was right, but the typed-fit check found an `st nat` value stored in
/// a destination typed `nat * nat`: the `if`, an argument of the local
/// fixpoint's self-call, was built at the enclosing function's result
/// `st nat`, so its lambda branch returned into that type's pair.
///
/// Fixed: an argument of a call of a local function is generated with the
/// parameter's declared type, not the enclosing function's result, as the
/// return type in force, and a match there is built at it
/// (<tt>Application\.eta_fun</tt>, a non-global callee), as for a global
/// callee.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename A> struct List;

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
};

struct LocalFixAliasAccJoin {
  template <typename a> using st = crane::fn<std::pair<a, uint64_t>(uint64_t)>;

  template <typename T1> static st<T1> sret(T1 a) {
    return [=, a = std::move(a)](uint64_t s) { return std::make_pair(a, s); };
  }

  static inline const uint64_t result = []() {
    return []() {
      crane::fn<st<uint64_t>(uint64_t)> f;
      auto go = [](List<uint64_t> l, crane::fn<st<uint64_t>(uint64_t)> acc,
                   uint64_t) -> st<uint64_t> {
        // Loop replaces the tail recursion: each recursive call updates the
        // loop variables.
        crane::fn<st<uint64_t>(uint64_t)> _loop_acc = std::move(acc);
        List<uint64_t> _loop_l = std::move(l);
        while (true) {
          if (std::holds_alternative<typename List<uint64_t>::Nil>(
                  _loop_l.v_mut())) {
            return sret<uint64_t>(UINT64_C(7));
          } else {
            auto &[_, a1] =
                std::get<typename List<uint64_t>::Cons>(_loop_l.v_mut());
            const List<uint64_t> &a1_value = *a1;
            _loop_acc =
                (false
                     ? crane::fn<st<uint64_t>(uint64_t)>(
                           [](uint64_t) { return sret<uint64_t>(UINT64_C(1)); })
                     : crane::fn<st<uint64_t>(uint64_t)>(std::move(_loop_acc)));
            _loop_l = List<uint64_t>(a1_value);
          }
        }
      };
      f = [=](uint64_t _pa0) {
        return go(
            List<uint64_t>::nil(),
            [](uint64_t) { return sret<uint64_t>(UINT64_C(2)); },
            _pa0);
      };
      return crane::apply2(f, UINT64_C(0), UINT64_C(3)).first;
    }();
  }();
};
