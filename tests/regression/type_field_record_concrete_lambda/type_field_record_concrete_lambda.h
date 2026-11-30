#pragma once
/// @file
/// Crane bug: in a record with a `Type` field that is used as data, a field
/// holding a lambda that uses its argument concretely -- `toN := fun b => if b
/// then 1 else 0` -- is emitted as a generic lambda, and the
/// `crane_erase_fn` adapter instantiates it at `crane::obj`: "value of type
/// 'const crane::obj' is not contextually convertible to 'bool'".  A
/// lambda binder is spelled at its concrete type only where the body
/// decomposes it (a structured binding or a member access); a condition,
/// arithmetic or a call is a concrete use just the same.  It shows once the
/// record is demoted to a struct, here by `algs : list alg`.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const List<A> *_loop_self = this;
    T1 _loop_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return _loop_a0;
      } else {
        const auto &[a1, a2] = std::get<typename List<A>::Cons>(_sv.v());
        _loop_self = crane_raw(a2);
        _loop_a0 = f(std::move(_loop_a0), a1);
      }
    }
  }
};

struct TypeFieldRecordConcreteLambda {
  struct alg {
    crane::obj z;
    crane::fn<uint64_t(crane::obj)> toN;
  };

  using T = crane::obj;
  static inline const alg bool_alg =
      alg{true, crane_erase_fn<uint64_t>([](bool b) {
        if (std::move(b)) {
          return UINT64_C(1);
        } else {
          return UINT64_C(0);
        }
      })};
  static inline const alg nat_alg = alg{
      UINT64_C(2), crane_erase_fn<uint64_t>([](const auto &n) { return n; })};
  static uint64_t run(const alg &a);
  static inline const List<alg> algs =
      List<alg>::cons(nat_alg, List<alg>::cons(bool_alg, List<alg>::nil()));
  static inline const uint64_t result = algs.template fold_left<uint64_t>(
      [](uint64_t acc, const alg &a) { return acc + run(a); },
      UINT64_C(0));
};
