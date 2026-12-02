#pragma once
/// @file
/// A loopified function methodified onto a {e template} inductive. The receiver
/// saved in the loop state is declared with the bare template name:
///
/// {v cannot form pointer to deduced class template specialization type use of
/// class template 'typename List::list' requires template arguments v}

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct List {
  /// Polymorphic lists and some operations
  template <typename A> struct list {
    // TYPES
    struct Nil {};

    struct Cons {
      A a;
      std::shared_ptr<typename List::template list<A>> l;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    list() {}

    explicit list(Nil _v) : v_(_v) {}

    explicit list(Cons _v) : v_(std::move(_v)) {}

    static typename List::template list<A> nil() {
      return typename List::template list<A>(Nil{});
    }

    static typename List::template list<A>
    cons(A a, crane::shared_child_slot<typename List::template list<A>> l) {
      return typename List::template list<A>(Cons{std::move(a), l.take()});
    }

    // MANIPULATORS
    ~list() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v)
          -> std::shared_ptr<typename List::template list<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->l);
          }
        }
        return nullptr;
      };
      std::shared_ptr<typename List::template list<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    list(const list &) = default;
    list &operator=(const list &) = default;
    list(list &&) = default;
    list &operator=(list &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t length() const {
      // Loop replaces the recursion; _pending counts the calls still to finish.
      std::size_t _pending = 0;
      const typename List::template list<A> *cur = this;
      while (true) {
        auto &&_sv = *cur;
        if (std::holds_alternative<typename List::list<A>::Nil>(_sv.v())) {
          uint64_t _result = 0;
          while (_pending != 0) {
            ++_result;
            --_pending;
          }
          return _result;
        } else {
          const auto &[_, l_] = std::get<typename List::list<A>::Cons>(_sv.v());
          ++_pending;
          cur = l_.get();
        }
      }
    }
  };

  template <typename A, typename F0>
  static List::list<A> remove(F0 &&eq_dec, const A &x, const List::list<A> &l);
};

struct LoopifySelfTemplateArgs {
  static List::list<uint64_t> rm(const List::list<uint64_t> &l);
  static inline const uint64_t test =
      rm(List::list<uint64_t>::cons(UINT64_C(1),
                                    List::list<uint64_t>::nil()))
          .length();
};

template <typename A, typename F0>
List::list<A> List::remove(F0 &&eq_dec, const A &x, const List::list<A> &l) {
  if (std::holds_alternative<typename List::list<A>::Nil>(l.v())) {
    return List::list<A>::nil();
  } else {
    const auto &[y, tl] = std::get<typename List::list<A>::Cons>(l.v());
    if (eq_dec(x, y)) {
      return remove<A>(eq_dec, x, *tl);
    }
    return List::list<A>::cons(y, remove<A>(eq_dec, x, *tl));
  }
}
