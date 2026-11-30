#pragma once
/// @file
/// In-place quicksort on an ST array (Lomuto partition), next to the pure
/// quicksort_fun. `STQuicksortProofs` shows that the two agree.

#include "crane_fn.h"
#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <crane_itree.h>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <valarray>
#include <variant>
#include <vector>

template <typename A> struct List;
enum class Refs;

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

  /// @p n plus the length of `xs`.
  uint64_t length_onto(uint64_t n) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const List<A> *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return n;
      } else {
        const auto &[_, a1] = std::get<typename List<A>::Cons>(_sv.v());
        _loop_self = crane_raw(a1);
        n = (n + 1);
      }
    }
  }

  /// filter
  template <typename F0> List<A> filter(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<A>::nil();
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0, a1] = std::get<typename List<A>::Cons>(_sv.v());
        if (f(a0)) {
          auto _cell = typename List<A>::Cons(a0, nullptr);
          List<A> &_node =
              (_write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                      : _root.emplace(std::move(_cell)));
          _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
          _loop_self = crane_raw(a1);
          continue;
        }
        _loop_self = crane_raw(a1);
        continue;
      }
    }
    return std::move(*_root);
  }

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

  /// Concatenation of two lists
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0, a1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(a0, nullptr);
        List<A> &_node =
            (_write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        _loop_self = crane_raw(a1);
        continue;
      }
    }
    return std::move(*_root);
  }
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
  /// Write @p xs into @p arr from position @p i on.
  template <typename T1 = void, typename T3>
  static void write_from(std::span<T3> arr, uint64_t i, const List<T3> &xs);
};

/// The Lomuto scan of <tt>arr[i\.\.hi-1]</tt> against the pivot value @p pv: an
/// element `<= pv` is swapped to @p s, the next free slot of the small
/// region <tt>lo\.\.s-1</tt>.  Returns the final @p s, with its bounds.  It
/// recurses on the accessibility of `hi - i`, which is erased; the
/// proofs are left as holes and closed below the definition.
uint64_t lomuto_scan(std::span<uint64_t> arr, uint64_t pv, uint64_t lo,
                     uint64_t hi, uint64_t i, uint64_t s);
/// Lomuto partition of <tt>arr[lo\.\.hi]</tt> around `arr[pividx]`; returns the
/// final position of the pivot, within <tt>lo\.\.hi</tt>.
uint64_t partition(std::span<uint64_t> arr, uint64_t lo, uint64_t hi,
                   uint64_t pividx);
/// In-place quicksort of <tt>arr[lo\.\.hi]</tt>.  The pivot comes out of an
/// effectful partition, so the recursion is not structural: it is on
/// the accessibility of `hi - lo`, which partition's bounds decrease.
/// The proofs are erased; no counter runs.
void quicksort_ST(std::span<uint64_t> arr, uint64_t lo, uint64_t hi);

template <typename F1>
  requires std::is_invocable_r_v<List<uint64_t>, F1 &, List<uint64_t>>
List<uint64_t> quicksort_fun_functional(const List<uint64_t> &l,
                                        F1 &&quicksort_fun0) {
  if (std::holds_alternative<typename List<uint64_t>::Nil>(l.v())) {
    return List<uint64_t>::nil();
  } else {
    const auto &[a0, a1] = std::get<typename List<uint64_t>::Cons>(l.v());
    const List<uint64_t> &a1_value = *a1;
    return quicksort_fun0(a1_value.filter([=](uint64_t x) {
      return x < a0;
    }))
               .app(List<uint64_t>::cons(a0, List<uint64_t>::nil()).app(
        quicksort_fun0(a1_value.filter([=](uint64_t x) { return a0 <= x; }))));
  }
}

struct STQuicksort {
  /// quicksort_fun, unfolded so it extracts here.
  static List<uint64_t> quicksort_fun(const List<uint64_t> &x);
  /// quicksort_ST_list at the C++ references.
  static List<uint64_t> quicksort_ST_mine(const List<uint64_t> &xs);
  /// <tt>List\.nth</tt> on `nat`, extracted for the C++ test driver.
  static uint64_t nth(uint64_t n, const List<uint64_t> &l, uint64_t default0);
  /// The elements of @p l, each followed by `", "`.
  static std::string list_to_string_helper(const List<uint64_t> &l);
  /// @p l printed between brackets, for comparing the two sorts.
  static std::string list_to_string(const List<uint64_t> &l);
  /// An unsorted input shared by both sorts.
  [[gnu::used]] static inline const List<uint64_t> input_lst1 =
      List<uint64_t>::cons(
          UINT64_C(212498),
          List<uint64_t>::cons(
              UINT64_C(127),
              List<uint64_t>::cons(
                  UINT64_C(5981),
                  List<uint64_t>::cons(
                      UINT64_C(2749812),
                      List<uint64_t>::cons(
                          UINT64_C(74879),
                          List<uint64_t>::cons(
                              UINT64_C(126),
                              List<uint64_t>::cons(
                                  UINT64_C(4),
                                  List<uint64_t>::cons(
                                      UINT64_C(51),
                                      List<uint64_t>::cons(
                                          UINT64_C(2412),
                                          List<uint64_t>::cons(
                                              UINT64_C(10645),
                                              List<uint64_t>::nil()))))))))));
  /// STQuicksort::input_lst1 sorted in place, printed; benchmarked against the
  /// pure sort.
  static std::string test_quicksort_ST();
  /// STQuicksort::input_lst1 sorted by STQuicksort::quicksort_fun, printed.
  static std::string test_quicksort_fun();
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

template <typename T1, typename T3>
void ST::write_from(std::span<T3> arr, uint64_t i, const List<T3> &xs) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  const List<T3> *_loop_xs = &xs;
  while (true) {
    if (std::holds_alternative<typename List<T3>::Nil>(_loop_xs->v())) {
      return;
    } else {
      const auto &[a0, a1] = std::get<typename List<T3>::Cons>(_loop_xs->v());
      arr[i] = a0;
      _loop_xs = crane_raw(a1);
      i = (i + 1);
    }
  }
}
