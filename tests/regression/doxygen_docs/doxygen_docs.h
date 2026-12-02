#pragma once
/// @file
/// Rocqdoc comments become Doxygen comments, attached by identity.
///
/// ## Markup
///
/// Every declaration kind below carries a comment: the header must write each
/// once, on its declaration, translated to Doxygen Markdown.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }
};

/// Things that have a size.
template <typename I, typename A>
concept Sized = requires {
  { I::size(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};

/// Something that can be scaled.
template <typename M>
concept Scalable = requires {
  typename M::t;
  { M::scale(std::declval<typename M::t>()) } -> std::same_as<typename M::t>;
};

struct DoxygenDocs {
  /// A shape: *either* of two alternatives.
  struct shape {
    // TYPES
    /// A circle of the given radius.
    struct Circle {
      uint64_t r;
    };

    /// A rectangle of the given width and height.
    struct Rect {
      uint64_t w;
      uint64_t h;
    };

    using variant_t = std::variant<Circle, Rect>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    shape() {}

    explicit shape(Circle _v) : v_(std::move(_v)) {}

    explicit shape(Rect _v) : v_(std::move(_v)) {}

    static shape circle(uint64_t r) { return shape(Circle{r}); }

    static shape rect(uint64_t w, uint64_t h) { return shape(Rect{w, h}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F0, typename F1>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F1 &, const uint64_t &, const uint64_t &>
  static P shape_rect(F0 &&f, F1 &&f0, const shape &s) {
    if (std::holds_alternative<shape::Circle>(s.v())) {
      const auto &[r] = std::get<shape::Circle>(s.v());
      return f(r);
    } else {
      const auto &[w, h] = std::get<shape::Rect>(s.v());
      return f0(w, h);
    }
  }

  template <typename P, typename F0, typename F1>
  static P shape_rec(F0 &&f, F1 &&f0, const shape &s) {
    return shape_rect<P>(f, f0, s);
  }

  /// A point in the plane.
  struct point {
    /// Its horizontal coordinate.
    uint64_t px;
    /// Its vertical coordinate.
    uint64_t py;
  };

  /// The area of @p s, a DoxygenDocs::shape:
  /// - a `Circle` counts its radius three times over itself;
  /// - a `Rect` multiplies its sides.
  ///
  /// For example:
  /// @code
  /// area (Rect 2 3) = 6
  /// @endcode
  static uint64_t area(const shape &s);

  /// `twice f x` applies @p f to @p x twice: see DoxygenDocs::area for a use.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename A, typename F0>
    requires std::is_invocable_r_v<A, F0 &, A> &&
             std::is_invocable_r_v<A, F0 &, const A &>
  static A twice(F0 &&f, const A &x) {
    return f(f(x));
  }

  /// Points are sized by their coordinates.
  struct sized_point {
    static uint64_t size(point p) { return p.px + p.py; }
  };

  static_assert(Sized<sized_point, point>);

  /// The total size of @p xs, by the instance of DoxygenDocs::Sized in scope.
  template <typename SizedI, typename A>
    requires Sized<SizedI, A>
  static uint64_t total(const List<A> &xs) {
    return xs.template fold_left<uint64_t>(
        [=](uint64_t acc, const A &x) { return acc + SizedI::size(x); },
        UINT64_C(0));
  }

  /// Two modules declare `scale` with different comments: each keeps its own.
  struct Small {
    /// Halves @p n.
    static uint64_t scale(uint64_t n);
  };

  /// The larger of the two scales.
  struct Large {
    /// Doubles @p n.
    static uint64_t scale(uint64_t n);
  };

  /// Ordinary `nat` scaled by DoxygenDocs::Large::scale: a backslash \\ and an
  /// at \@ sign are text, not commands.
  struct NatScalable {
    using t = uint64_t;
    static uint64_t scale(uint64_t n);
  };
};
