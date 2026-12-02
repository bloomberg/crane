#pragma once
/// @file
/// `Set Crane SharedVariant` and `Set Crane BoxedFields`, with a field typed by
/// a parameter: the alternative already lives in a shared block, so the field
/// is held in it directly, not in a `crane::field` box of its own. Values are
/// built at a pair and at a list, copied into a list, and read back.

#include "crane_variant.h"
#include "shared_variant.h"
#include <cstdint>
#include <optional>
#include <type_traits>
#include <utility>

/// Polymorphic lists and some operations
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    crane::shared_box<List<A>> l;
  };

  using variant_t = crane::shared_variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, List<A> l) {
    return List<A>(
        Cons{std::move(a), crane::shared_box<List<A>>::make(std::move(l))});
  }

  // MANIPULATORS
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
      if (crane::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = crane::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const A &>
  List<T1> map(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    crane::shared_box<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (crane::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<T1>::nil();
        (_write ? *(*_write =
                        crane::shared_box<List<T1>>::make(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l0] = crane::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<T1>::Cons(f(a), nullptr);
        List<T1> &_node =
            _write ? *(*_write =
                           crane::shared_box<List<T1>>::make(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &crane::get<typename List<T1>::Cons>(_node.v_mut()).l;
        cur = l0.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  /// Concatenation of two lists
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    crane::shared_box<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (crane::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write =
                        crane::shared_box<List<A>>::make(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l1] = crane::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(a, nullptr);
        List<A> &_node = _write ? *(*_write = crane::shared_box<List<A>>::make(
                                        std::move(_cell)))
                                : _root.emplace(std::move(_cell));
        _write = &crane::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur = l1.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct SharedVariantParamField {
  template <typename A, typename B> struct step {
    // TYPES
    struct Done {
      A a0;
    };

    struct More {
      B a0;
    };

    struct Both {
      A a0;
      B a1;
    };

    using variant_t = crane::shared_variant<Done, More, Both>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    step() {}

    explicit step(Done _v) : v_(std::move(_v)) {}

    explicit step(More _v) : v_(std::move(_v)) {}

    explicit step(Both _v) : v_(std::move(_v)) {}

    static step<A, B> done(A a0) { return step<A, B>(Done{std::move(a0)}); }

    static step<A, B> more(B a0) { return step<A, B>(More{std::move(a0)}); }

    static step<A, B> both(A a0, B a1) {
      return step<A, B>(Both{std::move(a0), std::move(a1)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename B, typename P, typename F0, typename F1,
            typename F2>
    requires std::is_invocable_r_v<P, F0 &, const A &> &&
             std::is_invocable_r_v<P, F1 &, const B &> &&
             std::is_invocable_r_v<P, F2 &, const A &, const B &>
  static P step_rect(F0 &&f, F1 &&f0, F2 &&f1, const step<A, B> &s) {
    if (crane::holds_alternative<typename step<A, B>::Done>(s.v())) {
      const auto &[a] = crane::get<typename step<A, B>::Done>(s.v());
      return f(a);
    } else if (crane::holds_alternative<typename step<A, B>::More>(s.v())) {
      const auto &[b] = crane::get<typename step<A, B>::More>(s.v());
      return f0(b);
    } else {
      const auto &[a, b] = crane::get<typename step<A, B>::Both>(s.v());
      return f1(a, b);
    }
  }

  template <typename A, typename B, typename P, typename F0, typename F1,
            typename F2>
  static P step_rec(F0 &&f, F1 &&f0, F2 &&f1, const step<A, B> &s) {
    return step_rect<A, B, P>(f, f0, f1, s);
  }

  template <typename A, typename B, typename F0, typename F1>
    requires std::is_invocable_r_v<uint64_t, F0 &, const A &> &&
             std::is_invocable_r_v<uint64_t, F1 &, const B &>
  static uint64_t weight(F0 &&fa, F1 &&fb, const step<A, B> &s) {
    if (crane::holds_alternative<typename step<A, B>::Done>(s.v())) {
      const auto &[a] = crane::get<typename step<A, B>::Done>(s.v());
      return fa(a);
    } else if (crane::holds_alternative<typename step<A, B>::More>(s.v())) {
      const auto &[b] = crane::get<typename step<A, B>::More>(s.v());
      return fb(b);
    } else {
      const auto &[a, b] = crane::get<typename step<A, B>::Both>(s.v());
      return fa(a) + fb(b);
    }
  }

  static uint64_t pair_sum(std::pair<uint64_t, uint64_t> p);
  static inline const List<step<std::pair<uint64_t, uint64_t>,
                                List<uint64_t>>> steps = crane::immortal(
      List<step<std::pair<uint64_t, uint64_t>, List<uint64_t>>>::cons(
          step<std::pair<uint64_t, uint64_t>, List<uint64_t>>::done(
              std::make_pair(UINT64_C(1), UINT64_C(2))),
          List<step<std::pair<uint64_t, uint64_t>, List<uint64_t>>>::cons(
              step<std::pair<uint64_t, uint64_t>, List<uint64_t>>::more(
                  List<uint64_t>::cons(
                      UINT64_C(3),
                      List<uint64_t>::cons(UINT64_C(4),
                                           List<uint64_t>::nil()))),
              List<step<std::pair<uint64_t, uint64_t>, List<uint64_t>>>::cons(
                  step<std::pair<uint64_t, uint64_t>, List<uint64_t>>::both(
                      std::make_pair(UINT64_C(5), UINT64_C(6)),
                      List<uint64_t>::cons(UINT64_C(7), List<uint64_t>::nil())),
                  List<step<std::pair<uint64_t, uint64_t>,
                            List<uint64_t>>>::nil()))));
  static inline const uint64_t result =
      steps.app(steps).template map<uint64_t>([](
          step<std::pair<uint64_t, uint64_t>, List<uint64_t>> _x0) -> uint64_t {
        return weight<std::pair<uint64_t, uint64_t>, List<uint64_t>>(
            pair_sum,
            [](const List<uint64_t> &l) {
              return l.template fold_left<uint64_t>(
                  [](uint64_t _x0, uint64_t _x1) -> uint64_t {
                    return _x0 + _x1;
                  },
                  UINT64_C(0));
            },
            _x0);
      })
          .template fold_left<uint64_t>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          UINT64_C(0));
};
