#pragma once
/// @file

#include <concepts>
#include <conslist.h>
#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct Datatypes {
  /// Concatenation of two lists.
  template <typename A>
  static crane::list<A> app(const crane::list<A> &l, crane::list<A> m);
};

struct List {
  /// `flat_map`.
  template <typename A, typename B, typename F>
  static crane::list<B> flat_map(F &&f, const crane::list<A> &l);
  template <typename A, typename B, typename F>
  static A fold_left(F &&f, const crane::list<B> &l, A a0);
};

/// A module type naming a mapped container of an element that recurses through
/// it, under a `BoxedComponent` box: the module's struct holds
/// `crane::list<crane::box<rose>>`, so the concept the module type becomes has
/// to ask for that type too, the element hole decided as everywhere else, or
/// the module satisfying the module type does not satisfy the concept:
/// `children`'s result is asked for by `std::same_as`.
struct BoxedElementConcept {
  struct rose {
    // TYPES
    struct Node {
      uint64_t n;
      crane::list<crane::box<rose>> kids;
    };

    using variant_t = std::variant<Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    rose() {}

    explicit rose(Node _v) : v_(std::move(_v)) {}

    static rose node(uint64_t n, crane::list<crane::box<rose>> kids) {
      return rose(Node{n, std::move(kids)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const uint64_t &,
                                   const crane::list<crane::box<rose>> &>
  static P rose_rect(F &&node, const rose &r) {
    const auto &[n, kids] = std::get<rose::Node>(r.v());
    return node(n, kids);
  }

  template <typename P, typename F> static P rose_rec(F &&node, const rose &r) {
    return rose_rect<P>(node, r);
  }

  static uint64_t size(const rose &r);

  struct Forest {
    static inline const crane::list<crane::box<rose>> forest = crane::cons(
        rose::node(1, crane::list<crane::box<rose>>{}),
        crane::cons(
            rose::node(
                2, crane::cons(rose::node(3, crane::list<crane::box<rose>>{}),
                               crane::list<crane::box<rose>>{})),
            crane::list<crane::box<rose>>{}));
    static uint64_t count(const crane::list<crane::box<rose>> &l);
    static crane::list<crane::box<rose>> children(const rose &r);
  };

  template <typename F> struct Measure {
    static const uint64_t &total() {
      static const uint64_t v =
          F::count(F::forest) +
          F::count(List::template flat_map<rose, rose>(F::children, F::forest));
      return v;
    }
  };

  using M = Measure<Forest>;
  static inline const uint64_t total = M::total();
};

template <typename M>
concept FOREST = requires {
  requires (requires {
    {
      M::forest
    }
    -> std::convertible_to<crane::list<crane::box<BoxedElementConcept::rose>>>;
  } || requires {
    {
      M::forest()
    }
    -> std::convertible_to<crane::list<crane::box<BoxedElementConcept::rose>>>;
  });
  {
    M::count(std::declval<crane::list<crane::box<BoxedElementConcept::rose>>>())
  } -> std::same_as<uint64_t>;
  {
    M::children(std::declval<BoxedElementConcept::rose>())
  } -> std::same_as<crane::list<crane::box<BoxedElementConcept::rose>>>;
};

template <typename A>
crane::list<A> Datatypes::app(const crane::list<A> &l, crane::list<A> m) {
  if (l.empty()) {
    return m;
  }
  const A &a = l.front();
  crane::list<A> l1 = l.tail();
  return crane::cons(a, app<A>(l1, std::move(m)));
}

template <typename A, typename B, typename F>
crane::list<B> List::flat_map(F &&f, const crane::list<A> &l) {
  if (l.empty()) {
    return crane::list<B>{};
  }
  const A &x = l.front();
  crane::list<A> l0 = l.tail();
  return Datatypes::app<B>(f(x), flat_map<A, B>(f, l0));
}

template <typename A, typename B, typename F>
A List::fold_left(F &&f, const crane::list<B> &l, A a0) {
  if (l.empty()) {
    return a0;
  }
  const B &b = l.front();
  crane::list<B> l0 = l.tail();
  return fold_left<A, B>(f, l0, f(std::move(a0), b));
}
