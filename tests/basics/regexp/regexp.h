#pragma once
/// @file
/// ## Regular expression matcher based on derivatives, inspired by the paper
/// of Owens, Reppy, and Turon.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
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

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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

struct Matcher {
  static bool char_eq(int64_t x, int64_t y);

  /// Regular expression abstract syntax.
  struct regexp {
    // TYPES
    struct Any {};

    struct Char {
      int64_t c;
    };

    struct Eps {};

    struct Cat {
      std::shared_ptr<regexp> r1;
      std::shared_ptr<regexp> r2;
    };

    struct Alt {
      std::shared_ptr<regexp> r1;
      std::shared_ptr<regexp> r2;
    };

    struct Zero {};

    struct Star {
      std::shared_ptr<regexp> r;
    };

    using variant_t = std::variant<Any, Char, Eps, Cat, Alt, Zero, Star>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    regexp() {}

    explicit regexp(Any _v) : v_(_v) {}

    explicit regexp(Char _v) : v_(std::move(_v)) {}

    explicit regexp(Eps _v) : v_(_v) {}

    explicit regexp(Cat _v) : v_(std::move(_v)) {}

    explicit regexp(Alt _v) : v_(std::move(_v)) {}

    explicit regexp(Zero _v) : v_(_v) {}

    explicit regexp(Star _v) : v_(std::move(_v)) {}

    static regexp any() { return regexp(Any{}); }

    static regexp Char_(int64_t c) { return regexp(Char{c}); }

    static regexp eps() { return regexp(Eps{}); }

    static regexp cat(crane::shared_child_slot<regexp> r1,
                      crane::shared_child_slot<regexp> r2) {
      return regexp(Cat{r1.take(), r2.take()});
    }

    static regexp alt(crane::shared_child_slot<regexp> r1,
                      crane::shared_child_slot<regexp> r2) {
      return regexp(Alt{r1.take(), r2.take()});
    }

    static regexp zero() { return regexp(Zero{}); }

    static regexp star(crane::shared_child_slot<regexp> r) {
      return regexp(Star{r.take()});
    }

    // MANIPULATORS
    ~regexp() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Any>(v_mut())) {
        return;
      }
      if (std::holds_alternative<Char>(v_mut())) {
        return;
      }
      if (std::holds_alternative<Eps>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Cat>(&v_mut())) {
        if (!((_alt->r1 && _alt->r1.use_count() == 1) ||
              (_alt->r2 && _alt->r2.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<Alt>(&v_mut())) {
        if (!((_alt->r1 && _alt->r1.use_count() == 1) ||
              (_alt->r2 && _alt->r2.use_count() == 1))) {
          return;
        }
      }
      if (std::holds_alternative<Zero>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Star>(&v_mut())) {
        if (!(_alt->r && _alt->r.use_count() == 1)) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<regexp>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Cat>(&_v)) {
          if (_alt->r1 && _alt->r1.use_count() == 1) {
            _stack.push_back(std::move(_alt->r1));
          }
          if (_alt->r2 && _alt->r2.use_count() == 1) {
            _stack.push_back(std::move(_alt->r2));
          }
        }
        if (auto *_alt = std::get_if<Alt>(&_v)) {
          if (_alt->r1 && _alt->r1.use_count() == 1) {
            _stack.push_back(std::move(_alt->r1));
          }
          if (_alt->r2 && _alt->r2.use_count() == 1) {
            _stack.push_back(std::move(_alt->r2));
          }
        }
        if (auto *_alt = std::get_if<Star>(&_v)) {
          if (_alt->r && _alt->r.use_count() == 1) {
            _stack.push_back(std::move(_alt->r));
          }
        }
      };
      _drain(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (_cur.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          _drain(_cur->v_mut());
        }
      }
    }

    regexp(const regexp &) = default;
    regexp &operator=(const regexp &) = default;
    regexp(regexp &&) = default;
    regexp &operator=(regexp &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G, typename H, typename I>
    requires std::is_invocable_r_v<P, F &, const int64_t &>
  static P regexp_rect(P any, F &&char_, P eps, G &&cat, H &&alt, P zero,
                       I &&star, const regexp &r) {
    if (std::holds_alternative<regexp::Any>(r.v())) {
      return any;
    } else if (std::holds_alternative<regexp::Char>(r.v())) {
      const auto &[c] = std::get<regexp::Char>(r.v());
      return char_(c);
    } else if (std::holds_alternative<regexp::Eps>(r.v())) {
      return eps;
    } else if (std::holds_alternative<regexp::Cat>(r.v())) {
      const auto &[r2, r3] = std::get<regexp::Cat>(r.v());
      return cat(
          *r2, regexp_rect<P>(any, char_, eps, cat, alt, zero, star, *r2), *r3,
          regexp_rect<P>(any, char_, eps, cat, alt, zero, star, *r3));
    } else if (std::holds_alternative<regexp::Alt>(r.v())) {
      const auto &[r2, r3] = std::get<regexp::Alt>(r.v());
      return alt(
          *r2, regexp_rect<P>(any, char_, eps, cat, alt, zero, star, *r2), *r3,
          regexp_rect<P>(any, char_, eps, cat, alt, zero, star, *r3));
    } else if (std::holds_alternative<regexp::Zero>(r.v())) {
      return zero;
    } else {
      const auto &[r0] = std::get<regexp::Star>(r.v());
      return star(*r0, regexp_rect<P>(std::move(any), char_, std::move(eps),
                                      cat, alt, std::move(zero), star, *r0));
    }
  }

  template <typename P, typename F, typename G, typename H, typename I>
  static P regexp_rec(P any, F &&char_, P eps, G &&cat, H &&alt, P zero,
                      I &&star, const regexp &r) {
    return regexp_rect<P>(std::move(any), char_, std::move(eps), cat, alt,
                          std::move(zero), star, r);
  }

  static bool regexp_eq(const regexp &r, const regexp &x);
  /// An optimized constructor for `Cat`.
  static regexp OptCat(const regexp &r2, const regexp &r3);
  /// Optimized version of `Alt`.
  static regexp OptAlt(const regexp &r2, const regexp &r3);
  /// If @p r accepts the empty string, return Eps, else return Zero.
  static regexp null(const regexp &r);
  static bool accepts_null(const regexp &r);
  /// This is the heart of the algorithm. It returns a regexp denoting { cs |
  /// (c::cs) in r }.
  static regexp deriv(const regexp &r, int64_t c);
  /// This calculates the derivative of a regular expression with respect to a
  /// string.
  static regexp derivs(regexp r, const List<int64_t> &cs);
  /// To see if @p cs matches @p r, calculate the derivative of @p r with
  /// respect to `s`, and see if the resulting regexp accepts the empty string.
  static bool deriv_parse(regexp r, const List<int64_t> &cs);
  static bool NullEpsOrZero(const regexp &r);
  /// From this, we can build a decidable regexp matcher by running the
  /// derivative-based parser.
  static bool parse(regexp r, const List<int64_t> &cs);
  static bool parse_bool(regexp r, const List<int64_t> &cs);
  static inline const regexp r1 = regexp::cat(
      regexp::star(regexp::Char_(INT64_C(0))), regexp::Char_(INT64_C(1)));
  static inline const List<int64_t> s1 = List<int64_t>::cons(
      INT64_C(0), List<int64_t>::cons(INT64_C(1), List<int64_t>::nil()));
  static inline const List<int64_t> s2 =
      List<int64_t>::cons(INT64_C(1), List<int64_t>::nil());
  static inline const List<int64_t> s3 =
      List<int64_t>::of({INT64_C(0), INT64_C(0), INT64_C(1)});
  static inline const List<int64_t> s4 =
      List<int64_t>::cons(INT64_C(0), List<int64_t>::nil());
};
