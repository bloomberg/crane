#pragma once
/// @file
/// A function whose result type is itself a function, defined by a match whose
/// branches already return function values.  Crane eta-expands the result but
/// then returns the branch's function object instead of applying it:
///
/// {v
/// no viable conversion from returned value of type
/// 'const std::function\<unsigned long long (unsigned long long)\>'
/// to function return type 'uint64_t'
/// v}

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

/// Implementation of `NAxiomsSig` by `nat`
struct Nat {};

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

struct EtaMatchReturnsFun {
  static inline const List<std::pair<uint64_t,
                                     crane::fn<uint64_t(uint64_t)>>> tbl =
      List<std::pair<uint64_t, crane::fn<uint64_t(uint64_t)>>>::cons(
          std::make_pair(UINT64_C(0), crane::fn<uint64_t(uint64_t)>(
                                          [](uint64_t x) { return x; })),
          List<std::pair<uint64_t, crane::fn<uint64_t(uint64_t)>>>::cons(
              std::make_pair(UINT64_C(1), crane::fn<uint64_t(uint64_t)>([](
                                              uint64_t x) { return (x + 1); })),
              List<std::pair<uint64_t, crane::fn<uint64_t(uint64_t)>>>::nil()));
  static uint64_t
  lookup(const List<std::pair<uint64_t, crane::fn<uint64_t(uint64_t)>>> &l,
         uint64_t k, uint64_t x0_);
  static inline const uint64_t test = lookup(tbl, UINT64_C(1), UINT64_C(5));
};
