#pragma once
/// @file
/// Crane bug: a local fixpoint capturing a pattern variable was given the type
/// a sibling branch binds under the same name. Loopify typed what a frame saves
/// from one flat list of every binding in the function, the first of a name
/// winning, so the frame of `go` in `adopted` declared `r` at `lim`, the `Tail`
/// branch's, and the generated C++ did not compile: no viable conversion from
/// `const bool` to `lim`.
///
/// `adopted`'s `go` calls back into `adopted`, so one machine runs both.
/// `separate`'s does not, and is given a machine of its own. In `shadowed` the
/// clash is with the function's own parameter.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <type_traits>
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

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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

struct LoopifyCaptureSiblingBranch {
  /// In a module of their own, or the functions become methods of `q` and
  /// `src`, and `LoopifyCaptureSiblingBranch::adopted` is not one machine with
  /// its `go`.
  struct T {
    struct lim {
      // TYPES
      struct Lim0 {
        uint64_t a0;
      };

      struct NoLim {};

      using variant_t = std::variant<Lim0, NoLim>;

    private:
      // DATA
      variant_t v_;

    public:
      // CREATORS
      lim() {}

      explicit lim(Lim0 _v) : v_(std::move(_v)) {}

      explicit lim(NoLim _v) : v_(_v) {}

      static lim lim0(uint64_t a0) { return lim(Lim0{a0}); }

      static lim nolim() { return lim(NoLim{}); }

      // MANIPULATORS
      inline variant_t &v_mut() { return v_; }

      // ACCESSORS
      const variant_t &v() const { return v_; }

      template <typename P, typename F> P lim_rec(F &&lim0, P noLim) const {
        return this->template lim_rect<P>(lim0, std::move(noLim));
      }

      template <typename P, typename F>
        requires std::is_invocable_r_v<P, F &, const uint64_t &>
      P lim_rect(F &&lim0, P noLim) const {
        if (std::holds_alternative<NoLim>(this->v())) {
          return noLim;
        }
        const auto &[n] = std::get<Lim0>(this->v());
        return lim0(n);
      }
    };

    struct q {
      // TYPES
      struct Tail {
        lim a0;
      };

      struct With {
        bool a0;
        std::shared_ptr<List<q>> a1;
        std::shared_ptr<q> a2;
      };

      using variant_t = std::variant<Tail, With>;

    private:
      // DATA
      variant_t v_;

    public:
      // CREATORS
      q() {}

      explicit q(Tail _v) : v_(std::move(_v)) {}

      explicit q(With _v) : v_(std::move(_v)) {}

      static q tail(lim a0) { return q(Tail{std::move(a0)}); }

      static q with(bool a0, List<q> a1, crane::shared_child_slot<q> a2) {
        return q(With{a0, std::make_shared<List<q>>(std::move(a1)), a2.take()});
      }

      // MANIPULATORS
      ~q() {
        // Release the children this node alone owns in a loop, not recursively,
        // so a deep value cannot overflow the stack.
        if (std::holds_alternative<Tail>(v_mut())) {
          return;
        }
        crane::small_vector<std::shared_ptr<q>> _stack = {};
        auto _drain = [&](variant_t &_v) {
          if (auto *_alt = std::get_if<With>(&_v)) {
            if (_alt->a1 && _alt->a1.use_count() == 1) {
              std::atomic_thread_fence(std::memory_order_acquire);
              auto _lp = _alt->a1.get();
              while (std::holds_alternative<List<q>::Cons>(_lp->v())) {
                auto &_lc = std::get<List<q>::Cons>(_lp->v_mut());
                _stack.push_back(std::make_shared<q>(std::move(_lc.a)));
                if (_lc.l && _lc.l.use_count() == 1) {
                  std::atomic_thread_fence(std::memory_order_acquire);
                  _lp = _lc.l.get();
                } else {
                  break;
                }
              }
              _alt->a1.reset();
            }
            if (_alt->a2 && _alt->a2.use_count() == 1) {
              _stack.push_back(std::move(_alt->a2));
            }
          }
        };
        _drain(v_mut());
        while (!_stack.empty()) {
          auto _cur = std::move(_stack.back());
          _stack.pop_back();
          if (_cur.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain(_cur->v_mut());
          }
        }
      }

      q(const q &) = default;
      q &operator=(const q &) = default;
      q(q &&) = default;
      q &operator=(q &&) = default;

      inline variant_t &v_mut() { return v_; }

      // ACCESSORS
      const variant_t &v() const { return v_; }

      template <typename P, typename F, typename G>
      P q_rec(F &&tail, G &&with) const {
        return this->template q_rect<P>(tail, with);
      }

      template <typename P, typename F, typename G>
        requires std::is_invocable_r_v<P, F &, const lim &>
      P q_rect(F &&tail, G &&with) const {
        const q *_self = this;

        // _stack holds the calls still to run and the work left after each.
        struct _call {
          const q *_self;
        };

        struct _after_q_rect {
          bool b;
          std::shared_ptr<List<q>> l;
          std::shared_ptr<q> q1;
        };

        using _frame = std::variant<_call, _after_q_rect>;
        P _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{_self});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            auto [_self] = std::move(std::get<_call>(_popped));
            _stack.pop_back();
            if (std::holds_alternative<Tail>(_self->v())) {
              const auto &[l] = std::get<Tail>(_self->v());
              _result = tail(l);
            } else {
              const auto &[b, l, q1] = std::get<With>(_self->v());
              _stack.emplace_back(_after_q_rect{b, l, q1});
              _stack.emplace_back(_call{q1.get()});
            }
          } else {
            auto [b, l, q1] = std::move(std::get<_after_q_rect>(_popped));
            _stack.pop_back();
            _result = with(b, *l, *q1, std::move(_result));
          }
        }
        return _result;
      }
    };

    struct src {
      // TYPES
      struct Flat {
        lim a0;
      };

      struct Deep {
        uint64_t a0;
        List<uint64_t> a1;
      };

      using variant_t = std::variant<Flat, Deep>;

    private:
      // DATA
      variant_t v_;

    public:
      // CREATORS
      src() {}

      explicit src(Flat _v) : v_(std::move(_v)) {}

      explicit src(Deep _v) : v_(std::move(_v)) {}

      static src flat(lim a0) { return src(Flat{std::move(a0)}); }

      static src deep(uint64_t a0, List<uint64_t> a1) {
        return src(Deep{a0, std::move(a1)});
      }

      // MANIPULATORS
      inline variant_t &v_mut() { return v_; }

      // ACCESSORS
      const variant_t &v() const { return v_; }
    };

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const lim &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &,
                                     const List<uint64_t> &>
    static P src_rect(F &&flat, G &&deep, const src &s) {
      if (std::holds_alternative<src::Flat>(s.v())) {
        const auto &[l] = std::get<src::Flat>(s.v());
        return flat(l);
      } else {
        const auto &[n, l] = std::get<src::Deep>(s.v());
        return deep(n, l);
      }
    }

    template <typename P, typename F, typename G>
    static P src_rec(F &&flat, G &&deep, const src &s) {
      return src_rect<P>(flat, deep, s);
    }
  };

  static bool adopted(bool w, const T::q &x);
  static uint64_t separate(const T::src &s);
  static uint64_t shadowed(const T::lim &r, const T::q &x);
  static inline const T::q leaf = T::q::tail(T::lim::nolim());
  static inline const T::q cut = T::q::tail(T::lim::lim0(3));
  static inline const bool adopted_keeps = adopted(
      true,
      T::q::with(false, List<T::q>::cons(
                            leaf, List<T::q>::cons(leaf, List<T::q>::nil())),
                 leaf));
  static inline const bool adopted_drops = adopted(
      true, T::q::with(true, List<T::q>::cons(leaf, List<T::q>::nil()), leaf));
  static inline const bool adopted_nested = adopted(
      true,
      T::q::with(false, List<T::q>::cons(
                            leaf,
                            List<T::q>::cons(
                                T::q::with(false, List<T::q>::cons(
                                                      cut, List<T::q>::nil()),
                                           leaf),
                                List<T::q>::nil())),
                 leaf));
  static inline const uint64_t separate_deep =
      separate(T::src::deep(10, List<uint64_t>::of({1, 2, 3})));
  static inline const uint64_t separate_flat =
      separate(T::src::flat(T::lim::lim0(4)));
  static inline const uint64_t shadowed_sum = shadowed(
      T::lim::lim0(9),
      T::q::with(true,
                 List<T::q>::of(
                     {leaf, cut, T::q::with(false, List<T::q>::nil(), cut)}),
                 leaf));
};
