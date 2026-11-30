#pragma once
/// @file
/// A `Global` store whose value type is chosen by the index: index `0`
/// holds lists, every other index numbers.  At a known index the value
/// type `V 0` reduces to `list X`, so an array made there is an array of
/// lists, whether `V` is a notation (a `match` in the type) or a global
/// definition (unfolded first), and whether the element type is generic
/// or concrete.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <crane_itree.h>
#include <cstdint>
#include <memory>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <valarray>
#include <variant>
#include <vector>

struct nat_ref_class;
template <typename A> struct List;
struct NatRef;
/// How references are represented over a location type `T`: the model
/// builds a reference from a location and reads the location back.
template <typename I, typename T>
concept RefClass = requires {
  { I::make_ref(std::declval<T>()) } -> std::convertible_to<crane::obj>;
  { I::ref_index(std::declval<crane::obj>()) } -> std::convertible_to<T>;
};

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

/// A reference located at a natural number; `A` is a phantom type.
struct NatRef {
  // DATA
  uint64_t a;

  // ACCESSORS
  NatRef clone() const { return {a}; }

  // CREATORS
  static NatRef mknatref(uint64_t a) { return {a}; }

  /// The location of a NatRef.
  uint64_t nat_ref_index() const {
    const auto &[a] = *this;
    return a;
  }
};

struct Global {
  /// The elements of @p arr below position @p i, in order, in front of
  /// @p acc: read from position `i - 1` down, each consed on, so the loop
  /// builds the list in place.
  ///
  /// @tparam _tcI0 instance of class RefClass
  template <typename _tcI0, typename T2, typename T3>
    requires RefClass<_tcI0, T2>
  static List<T3> read_below(std::span<const T3> arr, uint64_t i,
                             const List<T3> &acc);
  /// The elements of @p arr, in order.
  ///
  /// @tparam _tcI0 instance of class RefClass
  template <typename _tcI0, typename T2, typename T3>
    requires RefClass<_tcI0, T2>
  static List<T3> array_to_list(std::span<const T3> arr);
};

/// References located at natural numbers.
struct nat_ref_class {
  static crane::obj make_ref(uint64_t x) { return NatRef::mknatref(x); }

  static uint64_t ref_index(crane::obj _p_a0) {
    NatRef a0 = crane::any_cast<NatRef>(_p_a0);
    return a0.nat_ref_index();
  }
};

static_assert(RefClass<nat_ref_class, uint64_t>);

struct GlobalIndexedValueType {
  /// The value types as a global definition.
  template <typename x = void> using VD = crane::obj;

  /// @p n empty lists, the second then set to `x; y`, read back.
  template <typename T1>
  static List<List<T1>> lists_notation(uint64_t n, const T1 &x, const T1 &y) {
    std::vector<List<T1>> arr(static_cast<std::size_t>(n), List<T1>::nil());
    arr[UINT64_C(1)] = List<T1>::cons(x, List<T1>::cons(y, List<T1>::nil()));
    return Global::template array_to_list<nat_ref_class, uint64_t, List<T1>>(
        arr);
  }

  /// The same over the global definition.
  template <typename T1>
  static List<List<T1>> lists_definition(uint64_t n, const T1 &x, const T1 &y) {
    return lists_notation<T1>(n, x, y);
  }

  /// A reference at index `1` holds an `X`.
  template <typename T1> static T1 number_definition(T1 x) {
    std::shared_ptr<T1> r = std::make_shared<T1>(std::move(x));
    return *r;
  }

  /// At a concrete element type.
  static List<List<uint64_t>> lists_concrete(uint64_t n);
  static List<List<uint64_t>> via_notation(uint64_t n);
  static List<List<uint64_t>> via_definition(uint64_t n);
  static uint64_t number();
};

template <typename _tcI0, typename T2, typename T3>
  requires RefClass<_tcI0, T2>
List<T3> Global::read_below(std::span<const T3> arr, uint64_t i,
                            const List<T3> &acc) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  List<T3> _loop_acc = acc;
  while (true) {
    if (i <= 0) {
      return _loop_acc;
    }
    uint64_t i_ = i - 1;
    _loop_acc = List<T3>::cons(arr[i_], std::move(_loop_acc));
    i = i_;
  }
}

template <typename _tcI0, typename T2, typename T3>
  requires RefClass<_tcI0, T2>
List<T3> Global::array_to_list(std::span<const T3> arr) {
  uint64_t n = static_cast<uint64_t>(arr.size());
  return Global::template read_below<_tcI0, T2, T3>(arr, n, List<T3>::nil());
}
