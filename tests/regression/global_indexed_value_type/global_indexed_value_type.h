#pragma once
/// @file
/// A store whose value type is chosen by the code: code `0` holds lists,
/// every other code numbers.  At a known code the value type `V 0`
/// reduces to `list X`, so an array made there is an array of lists,
/// whether `V` is a notation (a `match` in the type) or a global
/// definition (unfolded first), and whether the element type is generic
/// or concrete.  The programs are written for <tt>ST\.run_global</tt>.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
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

template <typename A> struct List;
enum class Refs;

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

/// The types a program sees: references and arrays holding values of a
/// type.
enum class Refs { BUILD_REFS };

struct ST {
  /// The elements of @p arr below position @p i, in order, in front of
  /// @p acc: read from position `i - 1` down, each consed on, so the loop
  /// builds the list in place.
  template <typename T1 = void, typename T3>
  static List<T3> read_below(std::span<const T3> arr, uint64_t i,
                             const List<T3> &acc);
  /// A snapshot of the elements, in order; later writes do not change it.
  template <typename T1 = void, typename T3>
  static List<T3> array_to_list(std::span<const T3> arr);
};

struct Programs {
  /// The value types as a global definition.
  template <typename x = void> using VD = crane::obj;

  /// @p n empty lists, the second then set to `x; y`, read back.
  template <typename T1>
  static List<List<T1>> lists_notation(uint64_t n, const T1 &x, const T1 &y) {
    std::vector<List<T1>> arr(static_cast<std::size_t>(n), List<T1>::nil());
    arr[UINT64_C(1)] = List<T1>::cons(x, List<T1>::cons(y, List<T1>::nil()));
    return ST::template array_to_list<void, List<T1>>(arr);
  }

  /// The same over the global definition.
  template <typename T1>
  static List<List<T1>> lists_definition(uint64_t n, const T1 &x, const T1 &y) {
    return lists_notation<T1>(n, x, y);
  }

  /// A reference at code `1` holds an `X`.
  template <typename T1> static T1 number_definition(T1 x) {
    T1 r = std::move(x);
    return r;
  }

  /// At a concrete element type.
  static List<List<uint64_t>> lists_concrete(uint64_t n);
  /// Programs::lists_notation at `nat`.
  static List<List<uint64_t>> via_notation(uint64_t n);
  /// Programs::lists_definition at `nat`.
  static List<List<uint64_t>> via_definition(uint64_t n);
  /// Programs::number_definition at `nat`.
  static uint64_t number();
};

struct GlobalIndexedValueType {
  /// Programs::lists_concrete at the C++ references.
  static List<List<uint64_t>> lists_concrete(uint64_t x0_);
  /// Programs::via_notation at the C++ references.
  static List<List<uint64_t>> via_notation(uint64_t x0_);
  /// Programs::via_definition at the C++ references.
  static List<List<uint64_t>> via_definition(uint64_t x0_);
  /// Programs::number at the C++ references.
  static uint64_t number();
};

template <typename T1, typename T3>
List<T3> ST::read_below(std::span<const T3> arr, uint64_t i,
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

template <typename T1, typename T3>
List<T3> ST::array_to_list(std::span<const T3> arr) {
  uint64_t n = static_cast<uint64_t>(arr.size());
  return ST::template read_below<crane::obj, T3>(arr, n, List<T3>::nil());
}
