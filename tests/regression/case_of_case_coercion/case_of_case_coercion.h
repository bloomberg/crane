#pragma once
/// @file
/// Found by Ephyra (round 22). Case of case, as in round 1's
/// `case_of_case_result_type`: an `if` on a match whose scrutinee is a match
/// over `option PrimString.string`, one branch of which is itself a match on a
/// literal list returning its head (`option`). Expected: extracts; `k1 []`
/// picks the `None` head, so it is `"no"` and `ok = true` (length 2).
///
/// Fixed: under `CRANE_CHECK_IR` the coercion position check failed: the
/// position plan walked the scrutinee of the custom `option` match under the
/// function's return type (`string`), but lowering generates a custom match's
/// scrutinee under the match's own type (`option<string>`), so the coercion of
/// the list head was planned at the string position. The plan now walks a
/// custom match's scrutinee as lowering does.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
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

struct CaseOfCaseCoercion {
  static std::string k1(const List<uint64_t> &l);
  static inline const bool ok = static_cast<int64_t>(
      std::string_view{k1(List<uint64_t>::nil())}.size()) ==
                                INT64_C(2);
};
