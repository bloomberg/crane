#pragma once
/// @file

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename A> struct List;
struct Rv;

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
  template <typename T1>
  static std::optional<List<T1>> replace_nth(const List<T1> &l, uint64_t i,
                                             const T1 &x);
  static std::optional<rfile> write_r(const rfile &x0_, uint64_t x1_,
                                      const Rv &x2_);
};

/// A top-level inductive's sibling function whose type names the file's type
/// alias and whose body calls another function of the same file.
///
/// `write_r` stays a static function of `struct RegFile` instead of becoming
/// an inline method of `struct Rv`: the alias `rfile` and
/// `RegFile::replace_nth` are both declared after `struct Rv`. Crane used to
/// make it a method, and the header did not compile.
const std::optional<rfile> written =
    RegFile::write_r(List<Rv>::cons(
        Rv::ru(), List<Rv>::cons(Rv::rs(UINT64_C(1)),
                                 List<Rv>::cons(Rv::ru(), List<Rv>::nil()))),
                     UINT64_C(1), Rv::rs(UINT64_C(7)));
const uint64_t written_second = []() -> uint64_t {
  if (written.has_value()) {
    const List<Rv> &r = *written;
    if (std::holds_alternative<typename List<Rv>::Nil>(r.v())) {
      return 0;
    } else {
      const auto &[_, a1] = std::get<typename List<Rv>::Cons>(r.v());
      auto &&_sv0 = *a1;
      if (std::holds_alternative<typename List<Rv>::Nil>(_sv0.v())) {
        return 0;
      } else {
        const auto &[a00, _] = std::get<typename List<Rv>::Cons>(_sv0.v());
        if (std::holds_alternative<typename Rv::RU>(a00.v())) {
          return 0;
        } else {
          const auto &[n1] = std::get<typename Rv::RS>(a00.v());
          return n1;
        }
      }
    }
  } else {
    return 0;
  }
}();
const bool out_of_range = []() -> bool {
  auto _cs = RegFile::write_r(List<Rv>::cons(Rv::ru(), List<Rv>::nil()),
                              UINT64_C(5), Rv::ru());
  if (_cs.has_value()) {
    const List<Rv> &_x = *_cs;
    return false;
  } else {
    return true;
  }
}();

template <typename T1>
std::optional<List<T1>> RegFile::replace_nth(const List<T1> &l, uint64_t i,
                                             const T1 &x) {
  if (std::holds_alternative<typename List<T1>::Nil>(l.v())) {
    return std::optional<List<T1>>();
  } else {
    const auto &[a0, a1] = std::get<typename List<T1>::Cons>(l.v());
    if (i <= 0) {
      return std::make_optional<List<T1>>(
          List<T1>::cons(x, crane::shared_child(a1)));
    }
    uint64_t i_ = i - 1;
    auto _cs = RegFile::template replace_nth<T1>(*a1, i_, x);
    if (_cs.has_value()) {
      const List<T1> &t_ = *_cs;
      return std::make_optional<List<T1>>(List<T1>::cons(a0, t_));
    } else {
      return std::optional<List<T1>>();
    }
  }
}
