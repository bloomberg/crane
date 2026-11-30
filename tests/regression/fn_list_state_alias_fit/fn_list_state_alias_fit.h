#pragma once
/// @file
/// Found by Ephyra round 25. A list of functions whose result type is a
/// function-type alias (`st A := nat -> A * nat`), passed to a polymorphic
/// function at `A := nat -> st nat`. The template argument kept the alias,
/// `hd_or<crane::fn<st<uint64_t>(uint64_t)>>`, but the list literal was
/// built at its own annotation, which Rocq wrote with the alias unfolded
/// (`list (nat -> nat -> nat * nat)`), as `List<crane::fn<std::pair<uint64_t,
/// uint64_t>(uint64_t, uint64_t)>>`; the one-argument lambda did not convert
/// to the two-argument `crane::fn` ("no viable conversion"), and the
/// typed-fit check refused the list (argument, convert).
///
/// Fixed: a constructed argument whose annotation is the parameter's type
/// grouped otherwise once function aliases are unfolded is built at the
/// parameter's type (<tt>Calls\.argument_position</tt>,
/// <tt>Types\.regrouped_through_aliases</tt>).  An over-applied call no longer
/// reads its callee's variables off its position's type either, which
/// states its result applied to the excess arguments
/// (<tt>Calls\.plan_call</tt>'s `result_tvar_map`).

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include "shared_block.h"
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

struct FnListStateAliasFit {
  template <typename a> using st = crane::fn<std::pair<a, uint64_t>(uint64_t)>;

  template <typename T1> static st<T1> sret(T1 a) {
    return [=, a = std::move(a)](uint64_t s) { return std::make_pair(a, s); };
  }

  template <typename T1> static T1 hd_or(T1 d, const List<T1> &l) {
    if (std::holds_alternative<typename List<T1>::Nil>(l.v())) {
      return d;
    } else {
      const auto &[a0, _] = std::get<typename List<T1>::Cons>(l.v());
      return a0;
    }
  }

  static st<uint64_t> h(uint64_t k);
  static inline const uint64_t result = []() -> uint64_t {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto h_1 = crane::immortal(h(UINT64_C(3)));
    auto [a, s] = h_1(UINT64_C(5));
    return a * 100 + s;
  }();
};
