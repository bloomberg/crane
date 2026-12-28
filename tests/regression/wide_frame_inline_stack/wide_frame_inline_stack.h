#pragma once
/// @file
/// Crane bug (fixed), native stack: Loopify's explicit stack is a
/// `crane::small_vector<_frame>`, which kept its first 32 frames inline
/// whatever their size. `run`'s frame saves a `state`, a record of records by
/// value (262,152 bytes), so one call of `run` needed over 8 MB of native
/// stack, even at `depth = 0`: segmentation fault. (With a `state` of 32,776
/// bytes a call took 1.1 MB at -O2 and ran.) Expected: a bound on the inline
/// bytes, wide frames on the heap; `t 6` is 7.
///
/// qedb: `Cli/Driver.v` `run_client_at` rewritten so that it is one loop took
/// 3.8 MB of native stack for its first call (`client_state` is 43,392 bytes),
/// against 0.68 MB a level as native recursion.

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

struct WideFrameInlineStack {
  struct r0 {
    List<uint64_t> a0;
    List<uint64_t> b0;
    List<uint64_t> c0;
    List<uint64_t> d0;
    List<uint64_t> e0;
    List<uint64_t> f0;
    List<uint64_t> g0;
    List<uint64_t> h0;
  };

  struct r1 {
    r0 a1;
    r0 b1;
    r0 c1;
    r0 d1;
  };

  struct r2 {
    r1 a2;
    r1 b2;
    r1 c2;
    r1 d2;
  };

  struct r3 {
    r2 a3;
    r2 b3;
    r2 c3;
    r2 d3;
  };

  struct r4 {
    r3 a4;
    r3 b4;
    r3 c4;
    r3 d4;
  };

  struct r5 {
    r4 a5;
    r4 b5;
    r4 c5;
    r4 d5;
  };

  static inline const r0 z0 =
      r0{List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
         List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
         List<uint64_t>::nil(), List<uint64_t>::nil()};
  static inline const r1 z1 = r1{z0, z0, z0, z0};
  static inline const r2 z2 = r2{z1, z1, z1, z1};
  static inline const r3 z3 = r3{z2, z2, z2, z2};
  static inline const r4 z4 = r4{z3, z3, z3, z3};
  [[gnu::used]] static inline const r5 z5 = r5{z4, z4, z4, z4};

  struct state {
    uint64_t n;
    r5 big;
  };

  static state join(const state &s, const state &r);
  static state run(uint64_t depth, state s);
  static uint64_t t(uint64_t depth);
};
