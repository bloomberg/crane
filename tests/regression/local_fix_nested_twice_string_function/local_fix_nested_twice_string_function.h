#pragma once
/// @file
/// `twice` of a local fixpoint returning `string -> string`, whose branch is
/// `twice` of a `let`-bound local fixpoint applied to two of its four
/// arguments, a function transformer. The `let` in argument position is written
/// against the parameter's slot at its declared arity, as its body would be, so
/// the partial application's closure takes its two remaining arguments curried,
/// as `twice` calls it. Found by cranefuzz (round 50, FZ_PARR mode, seed
/// 50005). Expected: compiles; `t = 1`.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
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

enum class Comparison { EQ, LT, GT };

struct LocalFixNestedTwiceStringFunction {
  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A> &&
             std::is_invocable_r_v<A, F &, const A &>
  static A twice(F &&f, const A &x) {
    return f(f(x));
  }

  static inline const std::string s = []() {
    return twice<std::string>(
        []() {
          crane::fn<std::string(
              List<uint64_t>, crane::fn<std::string(std::string)>,
              std::string)> go =
              [](const List<uint64_t> &l, crane::fn<std::string(std::string)>,
                 const std::string &x) {
                return (std::holds_alternative<List<uint64_t>::Nil>(l.v())
                            ? crane::fn<std::string(std::string)>(
                                  [](const std::string &) {
                                    return std::string("");
                                  })
                            : crane::fn<std::string(std::string)>(twice<
                                  crane::fn<std::string(std::string)>>(
                                  []() {
                                    crane::fn<std::string(
                                        List<uint64_t>,
                                        crane::fn<std::string(
                                            crane::fn<std::string(std::string)>,
                                            std::string)>,
                                        crane::fn<std::string(std::string)>,
                                        std::string)> go2 = [](
                                        const List<uint64_t> &l0,
                                        const crane::fn<std::string(
                                            crane::fn<std::string(std::string)>,
                                            std::string)> &acc2,
                                        const crane::fn<
                                            std::string(std::string)> &x0,
                                        const std::string &x1) {
                                      return (
                                          std::holds_alternative<
                                              List<uint64_t>::Nil>(l0.v())
                                              ? crane::fn<std::string(
                                                    crane::fn<std::string(
                                                        std::string)>,
                                                    std::string)>(acc2)
                                              : crane::fn<std::string(
                                                    crane::fn<std::string(
                                                        std::string)>,
                                                    std::string)>(
                                                    [](
                                                        const crane::fn<
                                                            std::string(
                                                                std::string)> &f,
                                                        const std::string &x2)
                                                        -> std::string {
                                                      return (f(x2) +
                                                              "a")
                                                          .substr(0, 16777211);
                                                    }))(x0, x1);
                                    };
                                    return [=](crane::fn<
                                        std::string(std::string)> _pa0) {
                                      return [=, go2 = go2](std::string _pa1) {
                                        return go2(
                                            List<uint64_t>::cons(
                                                1,
                                                List<uint64_t>::cons(
                                                    2, List<uint64_t>::nil())),
                                            [](crane::fn<
                                                std::string(std::string)>,
                                               std::string) {
                                              return std::string("q");
                                            },
                                            _pa0,
                                            _pa1);
                                      };
                                    };
                                  }(),
                                  [](std::string x0) { return x0; })))(x);
              };
          return [=, go = std::move(go)](std::string _pa0) {
            return go(
                List<uint64_t>::cons(4, List<uint64_t>::nil()),
                [](std::string) { return std::string("z"); },
                _pa0);
          };
        }(),
        "");
  }();
  static inline const uint64_t t = []() {
    switch (static_cast<Comparison>(
                ((std::string_view{s}) <
                 (std::string_view{std::string_view("aaaa")})) +
                2 * ((std::string_view{s}) >
                     (std::string_view{std::string_view("aaaa")})))) {
    case Comparison::EQ: {
      return UINT64_C(1);
    }
    default: {
      return UINT64_C(0);
    }
    }
  }();
};
