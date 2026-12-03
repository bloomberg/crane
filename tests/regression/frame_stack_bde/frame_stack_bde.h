#pragma once
/// @file
/// Found by the BDE probe after Ephyra round 20. A non-tail recursion over a
/// list under `Mapping.BDE`: Loopify lowers it to a frame machine whose stack
/// is a `crane::small_vector`.
///
/// Expected: compiles with the BDE flavour; `total = 6`, `all_small = true`.
///
/// Fixed: the BDE `crane::small_vector` (theories/cpp_bde/small_vector.h) had
/// `push_back` only, and the frame machine pushes with
/// `_stack.emplace_back(...)`; it now has `emplace_back`. The frame then walked
/// the list with `crane_raw` of a `bsl::shared_ptr`, which had no overload;
/// crane_fn.h now takes any smart pointer with `get()`.

#include "small_vector.h"
#include <atomic>
#include <bsl_concepts.h>
#include <bsl_functional.h>
#include <bsl_iostream.h>
#include <bsl_memory.h>
#include <bsl_stdexcept.h>
#include <bsl_string.h>
#include <bsl_type_traits.h>
#include <bsl_variant.h>
#include <bsl_vector.h>
#include <initializer_list>
#include <ranges>
#include <utility>

using namespace BloombergLP;
template <class From, class To>
concept convertible_to = bsl::is_convertible<From, To>::value;

template <class T, class U>
concept same_as = bsl::is_same<T, U>::value && bsl::is_same<U, T>::value;

/// Polymorphic lists and some operations.
template <typename t_A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    t_A d_a;
    bsl::shared_ptr<List<t_A>> d_l;
  };

  using variant_t = bsl::variant<Nil, Cons>;

private:
  // DATA
  variant_t d_v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : d_v_(_v) {}

  explicit List(Cons _v) : d_v_(bsl::move(_v)) {}

  static List<t_A> nil() { return List<t_A>(Nil{}); }

  static List<t_A> cons(t_A a, List<t_A> l) {
    return List<t_A>(
        Cons{bsl::move(a), bsl::make_shared<List<t_A>>(bsl::move(l))});
  }

  static List<t_A> of(std::initializer_list<t_A> xs) {
    List<t_A> l = List<t_A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<t_A>::cons(x, bsl::move(l));
    }
    return l;
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> bsl::shared_ptr<List<t_A>> {
      if (auto *_alt = bsl::get_if<Cons>(&_v)) {
        if (_alt->d_l && _alt->d_l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return bsl::move(_alt->d_l);
        }
      }
      return nullptr;
    };
    bsl::shared_ptr<List<t_A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return d_v_; }

  // ACCESSORS
  const variant_t &v() const { return d_v_; }

  /// find whether a boolean function is satisfied by all the elements of a
  /// list.
  template <typename F>
    requires bsl::is_invocable_r_v<bool, F &, t_A &>
  bool forallb(F &&f) const {
    const List<t_A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<t_A> *_self;
    };

    struct _after_forallb {
      t_A a;
    };

    using _frame = bsl::variant<_call, _after_forallb>;
    bool _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (bsl::holds_alternative<_call>(_popped)) {
        auto [_self] = bsl::move(bsl::get<_call>(_popped));
        _stack.pop_back();
        if (bsl::holds_alternative<Nil>(_self->v())) {
          _result = true;
        } else {
          const auto &[a, l0] = bsl::get<Cons>(_self->v());
          _stack.emplace_back(_after_forallb{a});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [a] = bsl::move(bsl::get<_after_forallb>(_popped));
        _stack.pop_back();
        _result = f(a) && _result;
      }
    }
    return _result;
  }
};

struct FrameStackBde {
  static unsigned int sum(const List<unsigned int> &l);
  static inline const unsigned int total =
      sum(List<unsigned int>::of({1u, 2u, 3u}));
  static inline const bool all_small =
      List<unsigned int>::of({1u, 2u, 3u}).forallb(
          [](unsigned int x) { return x < 4u; });
};
