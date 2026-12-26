#pragma once
/// @file
/// A constructor's argument is a `match` that answers a function: one branch a
/// call answering a `crane::fn`, the other a partial application of a local
/// fixpoint, a closure. The two have no common type, so the lambda the `match`
/// becomes declares the one both convert to. Found by cranefuzz (FZ_ADT).
/// `t = 4`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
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

  template <typename U>
  explicit List(crane::source_node<List<U>> _node)
      : v_([&](const List<U> &_other) -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  List(const List<U> &_other) : List(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](List<A> &_to, const List<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename List<U>::Cons>(&_from.v())) {
            if (_src->l) {
              std::get<Cons>(_to.v_mut())
                  .l = std::make_shared<List<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Cons>(_to.v_mut()).l, _src->l);
            }
          }
        });
  }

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

struct ConstructorArgumentMatchLocalFix {
  struct e {
    // TYPES
    struct E0 {};

    struct F {
      uint64_t a0;
    };

    using variant_t = std::variant<E0, F>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    e() {}

    explicit e(E0 _v) : v_(_v) {}

    explicit e(F _v) : v_(std::move(_v)) {}

    static e e0() { return e(E0{}); }

    static e f(uint64_t a0) { return e(F{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename G> P e_rec(P e0, G &&f) const {
      return this->template e_rect<P>(std::move(e0), f);
    }

    template <typename P, typename G>
      requires std::is_invocable_r_v<P, G &, const uint64_t &>
    P e_rect(P e0, G &&f) const {
      if (std::holds_alternative<E0>(this->v())) {
        return e0;
      }
      const auto &[n] = std::get<F>(this->v());
      return f(n);
    }
  };

  template <typename A> struct d {
    // TYPES
    struct N {};

    struct C {
      A a0;
      std::shared_ptr<d<A>> a1;
    };

    using variant_t = std::variant<N, C>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    d() {}

    explicit d(N _v) : v_(_v) {}

    explicit d(C _v) : v_(std::move(_v)) {}

    static d<A> n() { return d<A>(N{}); }

    static d<A> c(A a0, crane::shared_child_slot<d<A>> a1) {
      return d<A>(C{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~d() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<d<A>> {
        if (auto *_alt = std::get_if<C>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<d<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    d(const d &) = default;
    d &operator=(const d &) = default;
    d(d &&) = default;
    d &operator=(d &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    A hd(A x) const {
      if (std::holds_alternative<N>(this->v())) {
        return x;
      }
      const auto &[a, _] = std::get<C>(this->v());
      return a;
    }

    template <typename T1, typename F> T1 d_rec(T1 n, F &&c) const {
      return this->template d_rect<T1>(std::move(n), c);
    }

    template <typename T1, typename F> T1 d_rect(T1 n, F &&c) const {
      const d<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const d<A> *_self;
      };

      struct _after_d_rect {
        A a;
        std::shared_ptr<d<A>> d1;
      };

      using _frame = std::variant<_call, _after_d_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<N>(_self->v())) {
            _result = n;
          } else {
            const auto &[a, d1] = std::get<C>(_self->v());
            _stack.emplace_back(_after_d_rect{a, d1});
            _stack.emplace_back(_call{d1.get()});
          }
        } else {
          auto [a, d1] = std::move(std::get<_after_d_rect>(_popped));
          _stack.pop_back();
          _result = c(a, *d1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static d<crane::fn<uint64_t(uint64_t)>> g(const e &x);
  static inline const uint64_t t =
      g(e::e0()).hd([](uint64_t x) { return x + 1; })(UINT64_C(3));
};
