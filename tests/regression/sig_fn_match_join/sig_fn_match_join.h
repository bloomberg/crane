#pragma once
/// @file
/// Found by Ephyra round 28. A `match` whose branches are `sig`s of a function
/// (`{f : nat -> nat | True}`, the witness under `Mapping.Shared`): one branch
/// `exist _ (fun _ => 1) I`, the other the result of a call (`pick h k1 k2 0`).
/// The match became an immediately invoked C++ lambda with no declared return
/// type, returning a bare lambda in one branch and a
/// `crane::fn<uint64_t(uint64_t)>` in the other ("return type
/// 'crane::fn\<...\>' must match previous return type '(lambda ...)'"). Over
/// plain `nat -> nat` the branches were joined at `crane::fn`.
///
/// Fixed: the join asked whether the branches' type is a function type of its
/// C++ spelling as written, `sig<fn(nat) -> nat>`, which is not one; it now
/// asks it of the type with aliases and component mappings unfolded
/// (`Match_types.declared_at`, `Coerce.aliases_in`), so the lambda is declared
/// at the witness's `crane::fn`.
///
/// Expected: compiles, `result = 1`.

#include "crane_fn.h"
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

struct SigFnMatchJoin {
  template <typename A> static A pick(bool b, A x, A y) {
    if (b) {
      return x;
    }
    return y;
  }

  static inline const uint64_t result = []() {
    crane::fn<uint64_t(uint64_t)> w = []() -> crane::fn<uint64_t(uint64_t)> {
      auto &&_sv = pick<List<bool>>(true, List<bool>::nil(),
                                    List<bool>::cons(true, List<bool>::nil()));
      if (std::holds_alternative<List<bool>::Nil>(_sv.v())) {
        return [](uint64_t) { return UINT64_C(1); };
      } else {
        const auto &[h, _] = std::get<List<bool>::Cons>(_sv.v());
        return pick<crane::fn<crane::fn<uint64_t(uint64_t)>(uint64_t)>>(
            h,
            [](uint64_t) {
              return [](uint64_t) { return UINT64_C(2); };
            },
            [](uint64_t) {
              return [](uint64_t) { return UINT64_C(3); };
            })(UINT64_C(0));
      }
    }();
    return w(UINT64_C(0));
  }();
};
