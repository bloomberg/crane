#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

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
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }
};

/// `f` calls its partner `g` at another instance, `g bool`, than its own,
/// passing a lambda over `bool`, and `g` passes it back to `f`. A lambda in a
/// function template has a new closure type in every instantiation, so were `g`
/// to take it as a deduced callable, `g<bool, L1>` would instantiate
/// `f<bool, L1 &>`, whose lambda `L2` instantiates `g<bool, L2>`, and so on
/// without end. The lambda's type flows back into the instantiation that makes
/// it, so `g` takes it as a `crane::fn` (`partner_closure_params`). With a
/// named callback instead the cycle closes and `g` deduces it
/// (`splice_partner_other_instance`), as it does where `g` does not pass it
/// back (`mutual_lambda_ground_instance`).
struct MutualLambdaOtherInstance {
  template <typename A, typename F0>
  static uint64_t f(F0 &&h, const A &y, uint64_t n) {
    if (n == 0) {
      return h(y);
    }
    uint64_t m = n - 1;
    return g<bool>(
        [](bool b) -> uint64_t {
          if (b) {
            return 10;
          }
          return 20;
        },
        true,
        m);
  }

  template <typename A>
  static uint64_t g(const std::type_identity_t<crane::fn<uint64_t(A)>> &h,
                    const A &x, uint64_t n) {
    if (n == 0) {
      return h(x) + 1;
    }
    uint64_t m = n - 1;
    return f<A>(h, x, m);
  }

  static uint64_t run(uint64_t n);
};
