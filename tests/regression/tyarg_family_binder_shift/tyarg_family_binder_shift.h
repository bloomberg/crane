#pragma once
/// @file
/// A type-level binder that leaves no variable in the ML scheme -- a family
/// over propositions, a proof -- still takes an argument position in the
/// Rocq application.  Read by list position, such an argument shifts every
/// later type argument onto the wrong scheme variable; read through the
/// schema's binder map, it has no variable at all.
/// - `after_family {A} (P : A -> Prop) {B}` has two scheme variables and
/// three written type arguments.  Its head declares only `B`'s `T2`, and
/// its body's annotations are still read in scheme variables: the match
/// on `l` is at `List<T2>`, not at whichever name sits first in the head.
/// - `nil_after_family` mentions `B` only in its result, so a call cannot
/// leave it to deduction and must name it at its own variable.
/// - `Fix_F` and `eq_sig_rect` are the library shapes of the same thing.

#include "crane_fn.h"
#include "obj.h"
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

struct TyargFamilyBinderShift {
  template <typename T2> static T2 after_family(T2 d, const List<T2> &l) {
    if (std::holds_alternative<typename List<T2>::Nil>(l.v())) {
      return d;
    } else {
      const auto &[a0, _] = std::get<typename List<T2>::Cons>(l.v());
      return a0;
    }
  }

  static inline const uint64_t picked = after_family<uint64_t>(
      UINT64_C(7), List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil()));

  template <typename T1, typename T2>
  static List<T2> nil_after_family(const T1 &) {
    return List<T2>::nil();
  }

  static inline const uint64_t empty_len =
      nil_after_family<uint64_t, bool>(UINT64_C(3)).length();

  template <typename T1, typename T2, typename F1>
    requires std::is_invocable_r_v<T2, F1 &, const T1 &>
  static T2 proof_then_type(const T1 &a, F1 &&f) {
    return f(a);
  }

  static inline const uint64_t applied = proof_then_type<uint64_t, uint64_t>(
      UINT64_C(4), [](uint64_t x) { return (x + 1); });
  static uint64_t count_down(uint64_t x);
  static inline const uint64_t counted = count_down(UINT64_C(5));
};
