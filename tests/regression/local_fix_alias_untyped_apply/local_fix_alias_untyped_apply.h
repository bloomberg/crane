#pragma once
/// @file
/// Found by Ephyra round 28. A top-level constant of a function-type alias
/// (`st A := nat -> A * nat`) defined by a local fixpoint over `st nat`,
/// applied to []: its accumulator is an `st nat` and both branches return
/// `sret _`. Under CRANE_CHECK_IR the typed-lowering check found an application
/// lowered with no type ("a apply lowered without a type, in f:
/// apply/1:apply/2:fixpoint"). The C++ compiled and was right. Kin of round
/// 15's `local_fix_alias_function_result` and round 25's
/// `local_fix_alias_acc_join`.
///
/// Fixed: the constant is eta-expanded, so the fixpoint's application is
/// applied once more; its Core type was read by dropping arrows from the
/// fixpoint's, which ran out at the alias `st nat`. The arrows are now dropped
/// through a function alias (`Type_util.strip_arrows_through_aliases`, read by
/// `Typed_checks.core_type_of` and `Calls.record_call_sig`), so the application
/// is a `nat * nat`.
///
/// Expected: extracts under CRANE_CHECK_IR, `result = 703`.

#include "crane_fn.h"
#include <atomic>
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
};

struct LocalFixAliasUntypedApply {
  template <typename A> using st = crane::fn<std::pair<A, uint64_t>(uint64_t)>;

  template <typename A> static st<A> sret(A a) {
    return [=, a = std::move(a)](uint64_t s) { return std::make_pair(a, s); };
  }

  static inline const st<uint64_t> f = [](uint64_t eta0_) {
    return []() {
      auto go = [](const List<bool> &l, const st<uint64_t> &) -> st<uint64_t> {
        // Tail recursion as a loop.
        const List<bool> *cur_l = &l;
        while (true) {
          if (std::holds_alternative<List<bool>::Nil>(cur_l->v())) {
            return sret<uint64_t>(UINT64_C(7));
          } else {
            const auto &[_, r] = std::get<List<bool>::Cons>(cur_l->v());
            cur_l = r.get();
          }
        }
      };
      return go(List<bool>::nil(), sret<uint64_t>(UINT64_C(9)));
    }()(eta0_);
  };
  static inline const uint64_t result = []() -> uint64_t {
    auto [a, s] = f(UINT64_C(3));
    return a * 100 + s;
  }();
};
