#pragma once
/// @file
/// Crane bug: a constant whose initialiser is a local fixpoint with a
/// `PrimString.string` accumulator that it only reads (`PrimString.sub`). The
/// lambda takes the accumulator as a `std::string_view`, and the call passes
/// `std::string_view("ab")`, but the local is declared
/// `crane::fn<std::string(List<uint64_t>, std::string)>`: "no matching function
/// for call to object of type 'crane::fn\<std::string (List\<uint64_t\>,
/// std::string)\>'". The same fixpoint in a function body (`k2`) failed alike.
/// Found by cranefuzz (round 49, FZ_SEP FZ_SANITIZE mode, seed 49006; not
/// specific to separate extraction). Expected: compiles; `k1` and `k2 n` are
/// the empty string, `t = 0`.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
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

struct ConstantLocalFixStringViewArgument {
  static inline const std::string k1 = []() {
    crane::fn<std::string(List<uint64_t>, std::string_view)> go =
        [](const List<uint64_t> &l, std::string_view acc_view) -> std::string {
          if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
            return 0uz <= acc_view.size() ? std::string(
                                                acc_view.substr(0uz, 0uz))
                                          : std::string();
          } else {
            return "";
          }
        };
    return go(List<uint64_t>::nil(), std::string_view("ab"));
  }();
  static std::string k2(uint64_t n);
  static constexpr uint64_t t = 0;
};
