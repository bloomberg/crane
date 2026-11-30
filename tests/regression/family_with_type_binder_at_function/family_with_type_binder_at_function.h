#pragma once
/// @file
/// Crane bug: a type family parameter that takes a type as well as a value,
/// instantiated at a constant family whose body is a function type, gets
/// the type of the applied result as its template argument.  `app2`'s
/// `P : Type -> nat -> Type` at `fun _ _ => nat -> nat` is called
/// `app2<uint64_t>` -- the type of `use2 1`, not of `use2` -- with a lambda
/// returning a closure: "no matching function for call to 'app2'".  The
/// same through a rank-2 motive `P : forall A, list A -> Type` at
/// `fun _ _ => nat -> nat`: "no matching function for call to 'grect'".
/// A family over values alone (`P : nat -> Type`) is instantiated at its
/// body (`regression/type_family_constant_motive`).

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include "shared_block.h"
#include "small_vector.h"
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

struct FamilyWithTypeBinderAtFunction {
  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, uint64_t &>
  static T1 app2(F0 &&f, uint64_t n) {
    return crane_any_cast<T1>(f(n));
  }

  static inline const List<uint64_t> use1 = app2<List<uint64_t>>(
      [](uint64_t n) {
        return List<uint64_t>::cons(
            n, List<uint64_t>::cons(n, List<uint64_t>::nil()));
      },
      UINT64_C(3));
  static uint64_t use2(uint64_t x0_);

  template <typename T1, typename T2, typename F1>
  static T1 grect(const T1 &f, F1 &&f0, const List<T2> &l) {
    if (std::holds_alternative<typename List<T2>::Nil>(l.v())) {
      return f;
    } else {
      const auto &[a0, a1] = std::get<typename List<T2>::Cons>(l.v());
      return crane_any_cast<T1>(f0(a0, *a1, grect<T1, T2>(f, f0, *a1)));
    }
  }

  static uint64_t clos(const List<uint64_t> &l, uint64_t x0_);
  static inline const uint64_t result =
      use1.length() + use2(UINT64_C(1)) +
      clos(List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())),
           UINT64_C(1));
};
