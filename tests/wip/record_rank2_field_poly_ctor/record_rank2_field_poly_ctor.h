#pragma once
/// @file
/// A natural transformation stored in a record field of quantified type,
/// `mkNt (fun X => nt6 X)`, read back with `run_nt r` and passed where the
/// quantifier is expected. Expected: 2 and 9. Actual: the C++ does not compile:
/// the box built for the field calls `nt6` at a type it is not declared at ("no
/// matching function for call to 'nt6'", "no viable conversion from lambda to
/// crane::fn\<crane::obj(crane::obj)\>"), and for `nt5`, made a method of
/// `two`, "no member named 'nt5' in 'crane::obj'". Fails on main 365a475ea too.
/// Found by Ephyra round 32 (FZ_RANK2).

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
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

struct RecordRank2FieldPolyCtor {
  template <typename A> struct box {
    // DATA
    A a0;

    // ACCESSORS
    box<A> clone() const { return {a0}; }

    template <typename U>
      requires crane_convertible<U, const A &>
    operator box<U>() const {
      return {[&]() -> U {
        if constexpr (crane_convertible<U, const A &>) {
          return crane_convert<U>(a0);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }

    // CREATORS
    static box<A> box0(A a0) { return {std::move(a0)}; }

    List<A> nt6() const {
      const auto &[x] = *this;
      return List<A>::cons(x, List<A>::nil());
    }

    template <typename T1, typename F> T1 box_rec(F &&box0) const {
      return this->template box_rect<T1>(box0);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &>
    T1 box_rect(F &&box0) const {
      const auto &[a] = *this;
      return box0(a);
    }
  };

  template <typename A> struct two {
    // DATA
    A a0;
    A a1;

    // ACCESSORS
    two<A> clone() const { return {a0, a1}; }

    template <typename U>
      requires crane_convertible<U, const A &>
    operator two<U>() const {
      return {[&]() -> U {
                if constexpr (crane_convertible<U, const A &>) {
                  return crane_convert<U>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }(),
              [&]() -> U {
                if constexpr (crane_convertible<U, const A &>) {
                  return crane_convert<U>(a1);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
    }

    // CREATORS
    static two<A> two0(A a0, A a1) { return {std::move(a0), std::move(a1)}; }

    box<A> nt5() const {
      const auto &[_, y] = *this;
      return box<A>::box0(y);
    }

    template <typename T1, typename F> T1 two_rec(F &&two0) const {
      return this->template two_rect<T1>(two0);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &, const A &>
    T1 two_rect(F &&two0) const {
      const auto &[a, a0] = *this;
      return two0(a, a0);
    }
  };

  template <typename F, typename G> struct ntbox {
    crane::fn<G(F)> run_nt;

    // ACCESSORS
    template <typename U0, typename U1>
      requires crane_convertible<U0, const F &> &&
               crane_convertible<U1, const G &>
    operator ntbox<U0, U1>() const {
      return {crane_convert<crane::fn<U1(U0)>>(run_nt)};
    }
  };

  template <typename F, typename G, typename X>
  static crane::rebind_t<G, X> run_nt(const ntbox<F, G> &n,
                                      crane::rebind_t<F, X> x) {
    return crane_container_cast<crane::rebind_t<G, X>>(
        n.run_nt(crane_container_cast<F>(std::move(x))));
  }

  template <typename F> static uint64_t use6(F &&h) {
    return h(box<uint64_t>::box0(4)).length() +
           h(box<bool>::box0(true)).length();
  }

  static inline const uint64_t t_1 = []() {
    return []() {
      auto r = ntbox<crane::obj, crane::obj>{
          [](const box<crane::obj> &_x) { return _x.nt6(); }};
      return use6([=, r = std::move(r)]<typename X>(const box<X> &x)
                      -> List<X> {
        return run_nt<box<crane::obj>, List<crane::obj>, X>(r, x);
      });
    }();
  }();

  template <typename F> static uint64_t use5(F &&h) {
    const auto &_sv = h(two<uint64_t>::two0(3, 9));
    const auto &[n] = _sv;
    return n;
  }

  static inline const uint64_t t_2 = []() {
    return []() {
      auto r = ntbox<crane::obj, crane::obj>{
          [](const auto &_x) { return _x.nt5(); }};
      return use5([=, r = std::move(r)]<typename X>(const two<X> &x) -> box<X> {
        return run_nt<two<crane::obj>, box<crane::obj>, X>(r, x);
      });
    }();
  }();
};
