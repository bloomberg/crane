#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct ReuseAlias {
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

  template <typename A, typename P, typename F>
  static P mylist_rect(P mynil0, F &&mycons0, const mylist<A> &m) {
    if (std::holds_alternative<typename mylist<A>::Mynil>(m.v())) {
      return mynil0;
    }
    const auto &[a, m0] = std::get<typename mylist<A>::Mycons>(m.v());
    return mycons0(a, *m0, mylist_rect<A, P>(std::move(mynil0), mycons0, *m0));
  }

  template <typename A, typename P, typename F>
  static P mylist_rec(P mynil0, F &&mycons0, const mylist<A> &m) {
    return mylist_rect<A, P>(std::move(mynil0), mycons0, m);
  }

  template <typename A> static uint64_t length(const mylist<A> &l) {
    if (std::holds_alternative<typename mylist<A>::Mynil>(l.v())) {
      return 0;
    }
    const auto &[_, xs] = std::get<typename mylist<A>::Mycons>(l.v());
    return length<A>(*xs) + 1;
  }

  /// Increment the head — candidate for reuse optimization when use_count = 1.
  static mylist<uint64_t> inc_head(const mylist<uint64_t> &l);
  /// Use the same list twice: once through inc_head, once directly. If reuse
  /// fires on the first call (because evaluation order is unspecified), the
  /// second use of l sees the already-mutated list.
  static std::pair<mylist<uint64_t>, mylist<uint64_t>>
  double_use(const mylist<uint64_t> &l);
  /// Pass the same list to two different functions.
  static std::pair<uint64_t, uint64_t> double_call(const mylist<uint64_t> &l);
  /// Alias through let-binding, then use both the alias and the original in a
  /// match.
  static std::pair<mylist<uint64_t>, uint64_t>
  alias_and_match(const mylist<uint64_t> &l);
  /// Build a result that refers to the scrutinee AND a pattern variable from
  /// the same match.
  static std::pair<mylist<uint64_t>, mylist<uint64_t>>
  scrutinee_in_branch(const mylist<uint64_t> &l);
  /// Chain inc_head: each call might try to reuse.
  static mylist<uint64_t> triple_inc(const mylist<uint64_t> &l);
};
