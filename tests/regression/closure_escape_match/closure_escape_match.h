#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct ClosureEscapeMatch {
  template <typename A> struct mylist {
    // TYPES
    struct Mynil {};

    struct Mycons {
      A a0;
      std::shared_ptr<mylist<A>> a1;
    };

    using variant_t = std::variant<Mynil, Mycons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mylist() {}

    explicit mylist(Mynil _v) : v_(_v) {}

    explicit mylist(Mycons _v) : v_(std::move(_v)) {}

    static mylist<A> mynil() { return mylist<A>(Mynil{}); }

    static mylist<A> mycons(A a0, crane::shared_child_slot<mylist<A>> a1) {
      return mylist<A>(Mycons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~mylist() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<mylist<A>> {
        if (auto *_alt = std::get_if<Mycons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<mylist<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    mylist(const mylist &) = default;
    mylist &operator=(const mylist &) = default;
    mylist(mylist &&) = default;
    mylist &operator=(mylist &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F1>
  static P mylist_rect(P f, F1 &&f0, const mylist<A> &m) {
    if (std::holds_alternative<typename mylist<A>::Mynil>(m.v())) {
      return f;
    } else {
      const auto &[y, m0] = std::get<typename mylist<A>::Mycons>(m.v());
      return f0(y, *m0, mylist_rect<A, P>(std::move(f), f0, *m0));
    }
  }

  template <typename A, typename P, typename F1>
  static P mylist_rec(P f, F1 &&f0, const mylist<A> &m) {
    return mylist_rect<A, P>(std::move(f), f0, m);
  }

  template <typename A> static uint64_t length(const mylist<A> &l) {
    if (std::holds_alternative<typename mylist<A>::Mynil>(l.v())) {
      return 0;
    } else {
      const auto &[_, xs] = std::get<typename mylist<A>::Mycons>(l.v());
      return length<A>(*xs) + 1;
    }
  }

  template <typename A>
  static mylist<A> app(const mylist<A> &l1, mylist<A> l2) {
    if (std::holds_alternative<typename mylist<A>::Mynil>(l1.v())) {
      return l2;
    } else {
      const auto &[x, xs] = std::get<typename mylist<A>::Mycons>(l1.v());
      return mylist<A>::mycons(x, app<A>(*xs, std::move(l2)));
    }
  }

  /// Return a closure wrapped in option — prevents uncurrying. The closure
  /// captures a pattern variable `hd` (a shared_ptr), which is an inlined
  /// _args.d_a0 inside the std::visit callback.
  static std::optional<crane::fn<mylist<uint64_t>(mylist<uint64_t>)>>
  make_prepender_opt(const mylist<mylist<uint64_t>> &l);
  /// Return a closure in a pair — prevents uncurrying. Captures pattern
  /// variables `x` and `xs`.
  static std::optional<crane::fn<std::pair<uint64_t, uint64_t>(std::monostate)>>
  make_pair_fn_opt(const mylist<uint64_t> &l);
  /// Nested matches with closures returned in option.
  static std::optional<crane::fn<uint64_t(uint64_t)>>
  nested_closure_opt(const mylist<uint64_t> &a, const mylist<uint64_t> &b);
  /// Closure stored in a product, capturing shared_ptr pattern variable.
  static std::pair<uint64_t, crane::fn<mylist<uint64_t>(mylist<uint64_t>)>>
  closure_in_pair(const mylist<mylist<uint64_t>> &l);
};
