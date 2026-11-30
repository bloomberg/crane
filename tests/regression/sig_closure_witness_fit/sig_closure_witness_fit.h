#pragma once
/// @file
/// Found by Ephyra round 28. With <tt>Mapping\.Shared</tt>'s `sig` its witness,
/// a
/// `sig` whose witness is a function returning a non-scalar
/// (`{f : bool -> list nat | True}`), built with `exist` from a lambda and
/// passed to a function. The typed-fit check found the lambda, a
/// `closure (bool) -> list nat`, put in the `sig<fn(bool) -> list nat>`
/// parameter (destination, unrelated). `result2`: a lambda whose result is
/// such a `sig`, as `hd_or`'s default, was refused the same way (argument,
/// unrelated, fn \<- closure). The C++ compiled and was right.
///
/// Fixed: the coercion machinery unfolded aliases and zero-argument
/// mappings but not a typed mapping whose C++ type is one of its
/// components; it now reads such a type as that component (`sig A P` is
/// `A`, <tt>Coerce\.aliases_in</tt>), so the closure is compared with the
/// witness's function type.
///
/// Expected: extracts under CRANE_CHECK_IR, `result = 31`,
/// `result2 = 5`.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include "small_vector.h"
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

struct SigClosureWitnessFit {
  static uint64_t use(const crane::fn<List<uint64_t>(bool)> &w);
  static inline const uint64_t result = use([](bool b) -> List<uint64_t> {
    if (b) {
      return List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(
              UINT64_C(2),
              List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil())));
    } else {
      return List<uint64_t>::cons(UINT64_C(4), List<uint64_t>::nil());
    }
  });

  /// The same as a function's result: a lambda returning a `sig` of a function,
  /// the default of SigClosureWitnessFit::hd_or (argument, unrelated, fn \<-
  /// closure).
  template <typename T1> static T1 hd_or(T1 d, const List<T1> &l) {
    if (std::holds_alternative<typename List<T1>::Nil>(l.v())) {
      return d;
    } else {
      const auto &[a0, _] = std::get<typename List<T1>::Cons>(l.v());
      return a0;
    }
  }

  static inline const uint64_t result2 = []() {
    return hd_or<crane::fn<crane::fn<List<uint64_t>(uint64_t)>(uint64_t)>>(
        [](uint64_t k) {
          return [=](uint64_t n) {
            return ListDef::template repeat<uint64_t>(UINT64_C(0), n + k);
          };
        },
        List<crane::fn<crane::fn<List<uint64_t>(uint64_t)>(uint64_t)>>::nil())(
        UINT64_C(2))(UINT64_C(3)).length();
  }();
};

template <typename T1> List<T1> ListDef::repeat(const T1 &x, uint64_t n) {
  if (n <= 0) {
    return List<T1>::nil();
  }
  uint64_t k = n - 1;
  return List<T1>::cons(x, ListDef::template repeat<T1>(x, k));
}
