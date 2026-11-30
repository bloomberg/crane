#pragma once
/// @file
/// Found by Ephyra (round 23, BDE flavour). A tail-recursive local
/// fixpoint whose accumulator is an <tt>option (nat -\>
/// PrimString\.string)</tt>
/// and whose recursive call passes `if b then Some (fun _ => "a") else acc`,
/// under <tt>Mapping\.BDE</tt> (<tt>PrimString\.string</tt> is `bsl::string`).
///
/// Expected: compiles, `result = 1`.
///
/// Fixed: "conditional expression is ambiguous;
/// 'optional\<fn\<std::string (unsigned int)\>\>' can be converted to
/// 'optional\<fn\<bsl::string (unsigned int)\>\>' and vice versa".  A string
/// literal's Core type (<tt>Core\.Type\.String</tt>, the type extraction gives
/// `"a"%pstring`) was spelled `std::string` whatever mapped
/// <tt>PrimString\.string</tt>; where it reached a written type -- here the
/// closure's result in the constructed argument -- it disagreed with the
/// flavour's `bsl::string`.  It is now spelled as the type mapping
/// <tt>PrimString\.string</tt> spells it.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <bsl_concepts.h>
#include <bsl_functional.h>
#include <bsl_iostream.h>
#include <bsl_memory.h>
#include <bsl_optional.h>
#include <bsl_stdexcept.h>
#include <bsl_string.h>
#include <bsl_string_view.h>
#include <bsl_type_traits.h>
#include <bsl_variant.h>
#include <bsl_vector.h>
#include <utility>

using namespace BloombergLP;
template <class From, class To>
concept convertible_to = bsl::is_convertible<From, To>::value;

template <class T, class U>
concept same_as = bsl::is_same<T, U>::value && bsl::is_same<U, T>::value;

template <typename t_A> struct List;

/// Polymorphic lists and some operations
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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : d_v_([&]() -> variant_t {
          if (bsl::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[d_a, d_l] =
                bsl::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> t_A {
                  if constexpr (crane_convertible<t_A, const CraneU &>) {
                    return crane_convert<t_A>(d_a);
                  } else {
                    throw bsl::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                (d_l ? bsl::make_shared<List<t_A>>(
                           crane_convert<List<t_A>>(*d_l))
                     : nullptr)};
          }
        }()) {}

  static List<t_A> nil() { return List<t_A>(Nil{}); }

  static List<t_A> cons(t_A a, List<t_A> l) {
    return List<t_A>(
        Cons{bsl::move(a), bsl::make_shared<List<t_A>>(bsl::move(l))});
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
};

struct BdeLoopAccFnStdString {
  static bsl::optional<crane::fn<bsl::string(unsigned int)>>
  last_fn(bool b, const List<unsigned int> &l,
          bsl::optional<crane::fn<bsl::string(unsigned int)>> z);
  static inline const unsigned int result = []() -> unsigned int {
    auto _cs =
        last_fn(true, List<unsigned int>::cons(1u, List<unsigned int>::nil()),
                bsl::optional<crane::fn<bsl::string(unsigned int)>>());
    if (_cs.has_value()) {
      const crane::fn<bsl::string(unsigned int)> &_x = *_cs;
      return 1u;
    } else {
      return 0u;
    }
  }();
};
