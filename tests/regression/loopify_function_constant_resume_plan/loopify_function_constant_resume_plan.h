#pragma once
/// @file
/// Under `Set Crane Loopify`, a constant `f` of type `st nat`, a name standing
/// for an arrow, applies a local fixpoint `go` that binds its recursive call by
/// `let`. The constant is generated eta-expanded to the arrow, and the
/// recursion plan counts its binders from that expansion as lowering does, so
/// `go` becomes a frame machine whose resume point the plan and the lowered
/// body agree on (checked by `CRANE_CHECK_IR`). Found by cranefuzz (round 53,
/// FZ_LIB mode, seed 53102). Expected: `t = 7`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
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

struct LoopifyFunctionConstantResumePlan {
  template <typename A> using st = crane::fn<std::pair<A, uint64_t>(uint64_t)>;

  template <typename A> static st<A> sret(A a) {
    return [=, a = std::move(a)](uint64_t s) { return std::make_pair(a, s); };
  }

  template <typename A> static A pick(bool b, A x, A y) {
    if (b) {
      return x;
    }
    return y;
  }

  static inline const st<uint64_t> f = []() {
    return [=](uint64_t eta0_) {
      return [&]() {
        auto go =
            [&](const List<uint64_t> &l, const st<uint64_t> &) -> st<uint64_t> {
              // _stack holds the calls still to run and the work left after
              // each.
              struct _call {
                const List<uint64_t> *l;
              };

              struct _after_go {};

              using _frame = std::variant<_call, _after_go>;
              st<uint64_t> _result{};
              crane::small_vector<_frame> _stack;
              _stack.emplace_back(_call{&l});
              while (!_stack.empty()) {
                _frame &_popped = _stack.back();
                if (std::holds_alternative<_call>(_popped)) {
                  const List<uint64_t> &l = *std::get<_call>(_popped).l;
                  _stack.pop_back();
                  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
                    _result = sret<uint64_t>(7);
                  } else {
                    const auto &[_, r] = std::get<List<uint64_t>::Cons>(l.v());
                    _stack.emplace_back(_after_go{});
                    _stack.emplace_back(_call{r.get()});
                  }
                } else {
                  _stack.pop_back();
                  st<uint64_t> rv = std::move(_result);
                  _result = pick<st<uint64_t>>(false, sret<uint64_t>(8),
                                               std::move(rv));
                }
              }
              return _result;
            };
        return go(
            List<uint64_t>::cons(1,
                                 List<uint64_t>::cons(2,
                                                      List<uint64_t>::nil())),
            sret<uint64_t>(7));
      }()(eta0_);
    };
  }();
  static inline const uint64_t t = f(UINT64_C(3)).first;
};
