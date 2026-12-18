#pragma once
/// @file
/// Regression (from qedb's verified SQL parser, Parser/Definitions.v's identity
/// options, `rule_entry` of `fun _ p => (fst p, seq_restart None (snd p))`): a
/// lambda passed where `curried ys (value x)` is expected, a type-level
/// fixpoint, with `value X = option bool * opts`, is built boxed and builds a
/// pair whose second component calls `restart None`. `restart` declares its
/// parameter at the closed type `option nat`, so the `None` is built at
/// `std::optional<uint64_t>`, not at the box's shape. Expected: `test` is 2.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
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

  template <typename U>
    requires crane_convertible<A, const U &>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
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

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

/// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
/// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
template <typename A, typename P> struct SigT {
  // DATA
  A x;
  P a1;

  // ACCESSORS
  SigT<A, P> clone() const { return {x, a1}; }

  template <typename U0, typename U1>
    requires crane_convertible<U0, const A &> &&
             crane_convertible<U1, const P &>
  operator SigT<U0, U1>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const A &>) {
                return crane_convert<U0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const P &>) {
                return crane_convert<U1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }
};

struct TypefixCurriedNoneCall {
  struct opts {
    std::optional<uint64_t> start;
    uint64_t step;
  };

  static opts restart(std::optional<uint64_t> n, const opts &o);
  enum class Nt { X, Y };

  template <typename P> static P nt_rect(P x, P y, Nt n) {
    switch (n) {
    case Nt::X: {
      return x;
    }
    case Nt::Y: {
      return y;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P nt_rec(P x, P y, Nt n) {
    return nt_rect<P>(std::move(x), std::move(y), n);
  }

  using value = crane::obj;

  struct sym {
    // TYPES
    struct A {};

    struct B {
      Nt x;
    };

    using variant_t = std::variant<A, B>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    sym() {}

    explicit sym(A _v) : v_(_v) {}

    explicit sym(B _v) : v_(std::move(_v)) {}

    static sym a() { return sym(A{}); }

    static sym b(Nt x) { return sym(B{x}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const Nt &>
  static P sym_rect(P a, F &&b, const sym &s) {
    if (std::holds_alternative<sym::A>(s.v())) {
      return a;
    }
    const auto &[x] = std::get<sym::B>(s.v());
    return b(x);
  }

  template <typename P, typename F> static P sym_rec(P a, F &&b, const sym &s) {
    return sym_rect<P>(std::move(a), b, s);
  }

  using semty = crane::obj;
  template <typename R = void> using curried = crane::obj;
  using entry = SigT<Nt, SigT<List<sym>, curried<value>>>;
  static entry rule_entry(Nt x, const List<sym> &ys, curried<value> f);
  static inline const entry e = rule_entry(
      Nt::X, List<sym>::cons(sym::a(),
                             List<sym>::cons(sym::b(Nt::X), List<sym>::nil())),
      crane_erase_fn(
          [](uint64_t, const std::pair<std::optional<bool>, opts> &p) {
            return std::make_pair(
                crane::obj(p.first),
                crane::obj(restart(std::optional<uint64_t>(), p.second)));
          }));
  static inline const uint64_t test = []() {
    const auto &_sv = e;
    const auto &[_, s] = _sv;
    const auto &[ys, _] = s;
    return ys.length();
  }();
};
