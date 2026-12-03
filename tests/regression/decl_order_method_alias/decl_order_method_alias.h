#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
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

struct Rv {
  // TYPES
  struct RU {};

  struct RS {
    uint64_t n;
  };

  using variant_t = std::variant<RU, RS>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Rv() {}

  explicit Rv(RU _v) : v_(_v) {}

  explicit Rv(RS _v) : v_(std::move(_v)) {}

  static Rv ru() { return Rv(RU{}); }

  static Rv rs(uint64_t n) { return Rv(RS{n}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

using rfile = List<Rv>;

struct RegFile {
  template <typename A>
  static std::optional<List<A>> replace_nth(const List<A> &l, uint64_t i,
                                            const A &x);
  static std::optional<rfile> write_r(const rfile &l, uint64_t i, const Rv &x);
};

/// A top-level inductive's sibling function whose type names the file's type
/// alias and whose body calls another function of the same file.
///
/// `write_r` stays a static function of `struct RegFile` instead of becoming an
/// inline method of `struct Rv`: the alias `rfile` and `RegFile::replace_nth`
/// are both declared after `struct Rv`. Crane used to make it a method, and the
/// header did not compile.
const std::optional<rfile> written = RegFile::write_r(
    List<Rv>::of({Rv::ru(), Rv::rs(1), Rv::ru()}), 1, Rv::rs(7));
const uint64_t written_second = []() -> uint64_t {
  if (written.has_value()) {
    const List<Rv> &r = *written;
    if (std::holds_alternative<List<Rv>::Nil>(r.v())) {
      return 0;
    } else {
      const auto &[_, l] = std::get<List<Rv>::Cons>(r.v());
      if (std::holds_alternative<List<Rv>::Nil>(l->v())) {
        return 0;
      } else {
        const auto &[r1, _] = std::get<List<Rv>::Cons>(l->v());
        if (std::holds_alternative<Rv::RU>(r1.v())) {
          return 0;
        } else {
          const auto &[n] = std::get<Rv::RS>(r1.v());
          return n;
        }
      }
    }
  } else {
    return 0;
  }
}();
const bool out_of_range = []() -> bool {
  auto _cs =
      RegFile::write_r(List<Rv>::cons(Rv::ru(), List<Rv>::nil()), 5, Rv::ru());
  return !_cs.has_value();
}();

template <typename A>
std::optional<List<A>> RegFile::replace_nth(const List<A> &l, uint64_t i,
                                            const A &x) {
  if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
    return std::optional<List<A>>();
  }
  const auto &[y, t] = std::get<typename List<A>::Cons>(l.v());
  if (i == 0) {
    return std::make_optional<List<A>>(List<A>::cons(x,
                                                     crane::shared_child(t)));
  }
  uint64_t i_ = i - 1;
  auto _cs = replace_nth<A>(*t, i_, x);
  if (_cs.has_value()) {
    const List<A> &t_ = *_cs;
    return std::make_optional<List<A>>(List<A>::cons(y, t_));
  }
  return std::optional<List<A>>();
}
