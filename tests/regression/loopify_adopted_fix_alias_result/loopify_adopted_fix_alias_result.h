#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }
};

/// A machine adopting a local fixpoint that calls back into its function, the
/// function's result written through a type abbreviation -- the shape of
/// `FMapList.map2` and `combine`.
///
/// The function returns `t C`; extraction gives the fixpoint the unfolded
/// `list (nat * C)`, and the C++ spells the two `t<T3>` and
/// `List<std::pair<uint64_t, T3>>`. The frame transform once told them apart by
/// that spelling, dropped the adoption the plan had made, and left `map2` the
/// recursion it is.
struct LoopifyAdoptedFixAliasResult {
  template <typename A> using t = List<std::pair<uint64_t, A>>;

  template <typename A>
  static t<A> option_cons(uint64_t k, const std::optional<A> &o,
                          List<std::pair<uint64_t, A>> l) {
    if (o.has_value()) {
      const A &e = *o;
      return List<std::pair<uint64_t, A>>::cons(std::make_pair(k, e),
                                                std::move(l));
    }
    return l;
  }

  template <typename A, typename B, typename C, typename F0>
  static t<C> map2_l(F0 &&f, const List<std::pair<uint64_t, A>> &m) {
    // Explicit stack for the non-tail recursion of map2_l.
    struct _call {
      const List<std::pair<uint64_t, A>> *m;
    };

    struct _after_map2_l {
      uint64_t k;
      A e;
    };

    using _frame = std::variant<_call, _after_map2_l>;
    t<C> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<std::pair<uint64_t, A>> &m = *m_ptr;
        if (std::holds_alternative<typename List<std::pair<uint64_t, A>>::Nil>(
                m.v())) {
          _result = List<std::pair<uint64_t, C>>::nil();
        } else {
          const auto &[p, l] =
              std::get<typename List<std::pair<uint64_t, A>>::Cons>(m.v());
          const auto &[k, e] = p;
          _stack.emplace_back(_after_map2_l{k, e});
          _stack.emplace_back(_call{l.get()});
        }
      } else {
        auto [k, e] = std::move(std::get<_after_map2_l>(_popped));
        _stack.pop_back();
        _result =
            option_cons<C>(k, f(std::make_optional<A>(e), std::optional<B>()),
                           std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename B, typename C, typename F0>
  static t<C> map2_r(F0 &&f, const List<std::pair<uint64_t, B>> &m) {
    // Explicit stack for the non-tail recursion of map2_r.
    struct _call {
      const List<std::pair<uint64_t, B>> *m;
    };

    struct _after_map2_r {
      uint64_t k;
      B e;
    };

    using _frame = std::variant<_call, _after_map2_r>;
    t<C> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<std::pair<uint64_t, B>> &m = *m_ptr;
        if (std::holds_alternative<typename List<std::pair<uint64_t, B>>::Nil>(
                m.v())) {
          _result = List<std::pair<uint64_t, C>>::nil();
        } else {
          const auto &[p, l] =
              std::get<typename List<std::pair<uint64_t, B>>::Cons>(m.v());
          const auto &[k, e] = p;
          _stack.emplace_back(_after_map2_r{k, e});
          _stack.emplace_back(_call{l.get()});
        }
      } else {
        auto [k, e] = std::move(std::get<_after_map2_r>(_popped));
        _stack.pop_back();
        _result =
            option_cons<C>(k, f(std::optional<A>(), std::make_optional<B>(e)),
                           std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename B, typename C, typename F0>
  static t<C> map2(F0 &&f, List<std::pair<uint64_t, A>> m, const t<B> &x) {
    // Explicit stack for the non-tail recursion of map2.
    struct _call {
      const t<B> *x;
      List<std::pair<uint64_t, A>> m;
    };

    struct _call_map2_aux {
      const List<std::pair<uint64_t, B>> *m_;
      A e;
      std::decay_t<F0> f;
      uint64_t k;
      std::shared_ptr<List<std::pair<uint64_t, A>>> l;
      List<std::pair<uint64_t, A>> m;
    };

    struct _after_map2 {
      std::decay_t<F0> f;
      uint64_t k;
      A e;
    };

    struct _after_map2_aux {
      std::decay_t<F0> f;
      uint64_t k_;
      B e_;
    };

    struct _after_map2_in_false {
      std::decay_t<F0> f;
      uint64_t k;
      A e;
      B e_;
    };

    using _frame = std::variant<_call, _call_map2_aux, _after_map2,
                                _after_map2_aux, _after_map2_in_false>;
    t<C> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&x, std::move(m)});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [x_ptr, m] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const t<B> &x = *x_ptr;
        if (std::holds_alternative<typename List<std::pair<uint64_t, A>>::Nil>(
                m.v_mut())) {
          _result = map2_r<A, B, C>(f, x);
        } else {
          auto &[p, l] =
              std::get<typename List<std::pair<uint64_t, A>>::Cons>(m.v_mut());
          const auto &[k, e] = p;
          _stack.emplace_back(_call_map2_aux{&x, e, f, k, l, m});
        }
      } else if (std::holds_alternative<_call_map2_aux>(_popped)) {
        auto [m_ptr_, e, f, k, l, m] =
            std::move(std::get<_call_map2_aux>(_popped));
        _stack.pop_back();
        const List<std::pair<uint64_t, B>> &m_ = *m_ptr_;
        if (std::holds_alternative<typename List<std::pair<uint64_t, B>>::Nil>(
                m_.v())) {
          _result = map2_l<A, B, C>(f, m);
        } else {
          const auto &[p0, l_] =
              std::get<typename List<std::pair<uint64_t, B>>::Cons>(m_.v());
          const auto &[k_, e_] = p0;
          if (k < k_) {
            _stack.emplace_back(_after_map2{f, k, std::move(e)});
            _stack.emplace_back(_call{&m_, *l});
          } else if (k_ < k) {
            _stack.emplace_back(_after_map2_aux{f, k_, e_});
            _stack.emplace_back(_call_map2_aux{l_.get(), std::move(e), f, k,
                                               std::move(l), std::move(m)});
          } else {
            _stack.emplace_back(_after_map2_in_false{f, k, std::move(e), e_});
            _stack.emplace_back(_call{l_.get(), *l});
          }
        }
      } else if (std::holds_alternative<_after_map2>(_popped)) {
        auto [f, k, e] = std::move(std::get<_after_map2>(_popped));
        _stack.pop_back();
        _result =
            option_cons<C>(k, f(std::make_optional<A>(e), std::optional<B>()),
                           std::move(_result));
      } else if (std::holds_alternative<_after_map2_aux>(_popped)) {
        auto [f, k_, e_] = std::move(std::get<_after_map2_aux>(_popped));
        _stack.pop_back();
        _result =
            option_cons<C>(k_, f(std::optional<A>(), std::make_optional<B>(e_)),
                           std::move(_result));
      } else {
        auto [f, k, e, e_] = std::move(std::get<_after_map2_in_false>(_popped));
        _stack.pop_back();
        _result = option_cons<C>(
            k, f(std::make_optional<A>(e), std::make_optional<B>(e_)),
            std::move(_result));
      }
    }
    return _result;
  }

  static std::optional<uint64_t> add_opt(std::optional<uint64_t> a,
                                         std::optional<uint64_t> b);
  static uint64_t sum(const List<std::pair<uint64_t, uint64_t>> &m);
  /// The keys `i * step`, ..., `(i + n - 1) * step`, each bound to its
  /// multiple.
  static t<uint64_t> keys(uint64_t n, uint64_t i, uint64_t step);
  static t<uint64_t> merged(uint64_t n);
};
