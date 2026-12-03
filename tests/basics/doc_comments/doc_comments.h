#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct DocComments {
  /// `DocComments::add` computes the sum of two natural numbers @p n and @p m.
  /// It works by structural recursion on @p n.
  static uint64_t add(uint64_t n, uint64_t m);

  /// A simple pair holding two values of possibly different types.
  template <typename A, typename B> struct pair {
    /// The first element of the pair.
    A fst;
    /// The second element of the pair.
    B snd;
  };

  /// `DocComments::mylist` is a polymorphic list type.
  template <typename A> struct mylist {
    // TYPES
    /// The empty list.
    struct Mynil {};

    /// Cons cell: an element followed by the rest of the list.
    struct Mycons {
      A a;
      std::shared_ptr<mylist<A>> l;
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

    static mylist<A> mycons(A a, crane::shared_child_slot<mylist<A>> l) {
      return mylist<A>(Mycons{std::move(a), l.take()});
    }

    // MANIPULATORS
    ~mylist() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<mylist<A>> {
        if (auto *_alt = std::get_if<Mycons>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->l);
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

  static uint64_t no_doc_comment(uint64_t x);

  /// The identity function: returns its argument unchanged.
  template <typename A> static A identity(A x) { return x; }

  /// `double n` returns `2 * n`.
  static uint64_t double_(uint64_t n);
  /// A simple color enumeration.
  enum class Color {
    RED, ///< Red color.
    GREEN, ///< Green color.
    BLUE ///< Blue color.
  };

  template <typename P>
  static P color_rect(P red0, P green0, P blue0, Color c) {
    switch (c) {
    case Color::RED: {
      return red0;
    }
    case Color::GREEN: {
      return green0;
    }
    case Color::BLUE: {
      return blue0;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P color_rec(P red0, P green0, P blue0, Color c) {
    return color_rect<P>(std::move(red0), std::move(green0), std::move(blue0),
                         c);
  }
};
