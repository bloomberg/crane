#pragma once
/// @file
/// Spans over a structural buffer.  `Buf A` is a test-only mapping of a
/// mutable buffer: a `std::vector<A>` with a read view `std::span<const A>`
/// (materialised by copying the elements) and a writable view `std::span<A>`
/// (borrow-only):
///
/// - `total` only reads: `std::span<const T>`.
/// - `bump` reads and writes an element: `std::span<T>`.
/// - `grow` writes an element and calls buf_resize, which may reallocate
/// (`WriteCanonical`, `InvalidatesViews`): not a span, the buffer by
/// reference, `std::vector<T>&`.
/// - `window_total` passes a subspan (buf_window, a view borrowed from
/// its argument) straight to buf_total: no copy.
/// - `window` returns the subspan as a Buf: it escapes its owner, and is
/// materialised as a `std::vector`.
/// - `fresh_window_total` takes a subspan of a temporary buffer, bound
/// ahead of the call that reads it twice: the temporary is bound ahead
/// of it, so that it outlives the view.
/// - `self_append` appends a buffer to itself: buf_append reads `src`
/// through a view and resizes `dst`, so the view of the same buffer
/// would dangle; Crane passes a view of a copy instead.
/// - `Ring A` has a borrow-only read view: a subrange of one escaping its
/// owner is refused at extraction.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <crane_st.h>
#include <cstdint>
#include <memory>
#include <numeric>
#include <ranges>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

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
};

struct StructuralSpans {
  static uint64_t total(std::span<const uint64_t> x0_);
  static void bump(std::span<uint64_t> b, uint64_t i);
  static void grow(std::vector<uint64_t> &b, uint64_t n);
  static uint64_t window_total(std::span<const uint64_t> b);
  static std::vector<uint64_t> window(std::span<const uint64_t> b);
  /// A subspan of a temporary buffer, bound ahead of buf_total (which
  /// places its argument twice): the temporary is bound ahead too, so
  /// that it outlives the view.
  static uint64_t fresh_window_total(uint64_t n);
  static void self_append(std::vector<uint64_t> &b);
  static std::pair<std::pair<std::pair<List<uint64_t>, uint64_t>, uint64_t>,
                   List<uint64_t>> scenario(uint64_t n);
};
