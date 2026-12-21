#pragma once
/// @file

#include "crane_fn.h"
#include "lazy.h"
#include <atomic>
#include <cstdint>
#include <memory>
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }
};

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane: generated program, shrunk by ephyra and delta-reduced
/// (unrelated-looking declarations kept are needed for the trigger).
///
/// A `fold_right` step lambda over `list pt` passes
/// `match e5 with [] | [_] | _ :: _ :: _ => ..` as a local fixpoint's argument
/// while the fixpoint's step folds over `e5`: the nested match calls `v_mut()`
/// on a `const List<pt>` ("function is not marked const"). The eta closure
/// around the partial application captures `e5` by copy, so `e5` is `const` in
/// its body, while the ownership plan, made over Core, saw the match where `e5`
/// is owned. Same family as the fixed sum_match_const_v_mut.
struct FoldStepListMatchConstVMut {
  struct pt {
    uint64_t px;
    bool py;
  };

  struct stream {
    // TYPES
    template <typename S0 = stream> struct SCons_ {
      uint64_t a0;
      S0 a1;
    };

    using SCons = SCons_<>;
    using variant_t = std::variant<SCons>;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    stream() {}

    explicit stream(SCons _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit stream(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static stream scons(uint64_t a0, stream a1) {
      return stream(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<0>, a0, std::move(a1)));
    }

    explicit stream(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

    template <typename F> static stream lazy_(F &&thunk) {
      return stream(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  static inline const uint64_t t_2 = []() {
    crane::fn<List<int64_t>(List<bool>)> w62 =
        [](List<bool>) { return List<int64_t>::nil(); };
    List<int64_t> w63 = w62(List<bool>::nil());
    return (w63.template fold_left<uint64_t>(
                [](uint64_t w65, int64_t e) {
                  int64_t abs2 =
                      e < 0 ? static_cast<int64_t>(-static_cast<uint64_t>(e))
                            : e;
                  return (w65 * 3 +
                          (static_cast<uint64_t>(abs2 < 0 ? 0 : abs2) * 2 +
                           (e < 0 ? UINT64_C(1) : UINT64_C(0)))) %
                         UINT64_C(10007);
                },
                UINT64_C(1)) + [&]() {
                  List<int64_t> w63 = w62(List<bool>::nil());
                  return w63.template fold_left<uint64_t>(
                      [](uint64_t w65, int64_t e) {
                        int64_t abs1 = e < 0 ? static_cast<int64_t>(
                                                   -static_cast<uint64_t>(e))
                                             : e;
                        return (
                            w65 * 3 +
                            (static_cast<uint64_t>(abs1 < 0 ? 0 : abs1) * 2 +
                             (e < 0 ? UINT64_C(1) : UINT64_C(0)))) %
                               UINT64_C(10007);
                      },
                      UINT64_C(1));
                }()) %
           UINT64_C(10007);
  }();
};
