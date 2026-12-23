#pragma once
/// @file
/// Member functions of `d` whose parameters and results hold `d A` and
/// `d (d A)` inside an `option`, a `list`, a pair and a function. Expected:
/// `t1` is 4, `t2` is 5, `t3` is 10.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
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

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

struct MethodSignatureNestedInContainers {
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
    struct Nil {};

    struct Cons {
      A a0;
      std::shared_ptr<d<A>> a1;
    };

    struct Opt {
      std::shared_ptr<std::optional<d<A>>> a0;
      std::shared_ptr<List<d<A>>> a1;
    };

    using variant_t = std::variant<Nil, Cons, Opt>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    d() {}

    explicit d(Nil _v) : v_(_v) {}

    explicit d(Cons _v) : v_(std::move(_v)) {}

    explicit d(Opt _v) : v_(std::move(_v)) {}

    static d<A> nil() { return d<A>(Nil{}); }

    static d<A> cons(A a0, crane::shared_child_slot<d<A>> a1) {
      return d<A>(Cons{std::move(a0), a1.take()});
    }

    static d<A> opt(std::optional<d<A>> a0, List<d<A>> a1) {
      return d<A>(Opt{std::make_shared<std::optional<d<A>>>(std::move(a0)),
                      std::make_shared<List<d<A>>>(std::move(a1))});
    }

    // MANIPULATORS
    ~d() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Nil>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Cons>(&v_mut())) {
        if (!(_alt->a1 && _alt->a1.use_count() == 1)) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<d<A>>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<Opt>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            if (_alt->a0->has_value()) {
              _stack.push_back(std::make_shared<d<A>>(std::move(*(*_alt->a0))));
            }
            _alt->a0.reset();
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a1.get();
            while (std::holds_alternative<typename List<d<A>>::Cons>(_lp->v())) {
              auto &_lc = std::get<typename List<d<A>>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<d<A>>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
              } else {
                break;
              }
            }
            _alt->a1.reset();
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

    d(const d &) = default;
    d &operator=(const d &) = default;
    d(d &&) = default;
    d &operator=(d &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    std::optional<d<d<A>>> first() const {
      auto &&_sv = this->kids();
      if (std::holds_alternative<typename List<d<A>>::Nil>(_sv.v())) {
        return std::optional<d<d<A>>>();
      } else {
        const auto &[x, _] = std::get<typename List<d<A>>::Cons>(_sv.v());
        return std::make_optional<d<d<A>>>(x.wrap());
      }
    }

    List<d<A>> kids() const {
      if (std::holds_alternative<Nil>(this->v())) {
        return List<d<A>>::nil();
      } else if (std::holds_alternative<Cons>(this->v())) {
        const auto &[_, r] = std::get<Cons>(this->v());
        return List<d<A>>::cons(*r, List<d<A>>::nil());
      } else {
        const auto &[o, l] = std::get<Opt>(this->v());
        if ((*o).has_value()) {
          const d<A> &x = **o;
          return List<d<A>>::cons(x, crane::shared_child(l));
        }
        return *l;
      }
    }

    template <typename F>
    std::pair<std::optional<d<d<A>>>, List<d<A>>>
    both(const std::optional<d<d<A>>> &o, const List<d<A>> &l, F &&f) const {
      return std::make_pair(
          [&]() -> std::optional<d<d<A>>> {
            return o.has_value() ? std::make_optional<d<d<A>>>(*o)
                                 : std::make_optional<d<d<A>>>(f(*this));
          }(),
          List<d<A>>::cons(*this, l));
    }

    d<d<A>> wrap() const { return d<d<A>>::cons(*this, d<d<A>>::nil()); }

    A hd(A x) const {
      if (std::holds_alternative<Cons>(this->v())) {
        const auto &[a, _] = std::get<Cons>(this->v());
        return a;
      } else {
        return x;
      }
    }

    template <typename T1, typename F, typename G>
    T1 d_rec(T1 nil0, F &&cons0, G &&opt) const {
      return this->template d_rect<T1>(std::move(nil0), cons0, opt);
    }

    template <typename T1, typename F, typename G>
    T1 d_rect(T1 nil0, F &&cons0, G &&opt) const {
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
          if (std::holds_alternative<Nil>(_self->v())) {
            _result = nil0;
          } else if (std::holds_alternative<Cons>(_self->v())) {
            const auto &[a, d1] = std::get<Cons>(_self->v());
            _stack.emplace_back(_after_d_rect{a, d1});
            _stack.emplace_back(_call{d1.get()});
          } else {
            const auto &[o, l] = std::get<Opt>(_self->v());
            _result = opt(*o, *l);
          }
        } else {
          auto [a, d1] = std::move(std::get<_after_d_rect>(_popped));
          _stack.pop_back();
          _result = cons0(a, *d1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static inline const d<uint64_t> mk = d<uint64_t>::opt(
      std::make_optional<d<uint64_t>>(d<uint64_t>::cons(4, d<uint64_t>::nil())),
      List<d<uint64_t>>::cons(d<uint64_t>::cons(5, d<uint64_t>::nil()),
                              List<d<uint64_t>>::nil()));
  static uint64_t h2(const d<d<uint64_t>> &t);
  static inline const uint64_t t1 = []() -> uint64_t {
    auto _cs = mk.first();
    if (_cs.has_value()) {
      const d<d<uint64_t>> &x = *_cs;
      return h2(x);
    } else {
      return 0;
    }
  }();
  static inline const uint64_t t2 = []() -> uint64_t {
    auto [o, l] = mk.both(
        std::optional<d<d<uint64_t>>>(),
        List<d<uint64_t>>::cons(
            d<uint64_t>::cons(7, d<uint64_t>::nil()),
            List<d<uint64_t>>::cons(d<uint64_t>::nil(),
                                    List<d<uint64_t>>::nil())),
        [](const d<uint64_t> &_x) { return _x.wrap(); });
    if (o.has_value()) {
      const d<d<uint64_t>> &n = *o;
      return l.length() + n.hd(d<uint64_t>::nil()).kids().length();
    } else {
      return 0;
    }
  }();
  static inline const uint64_t t3 = []() -> uint64_t {
    auto [o, l] =
        d<uint64_t>::cons(1, d<uint64_t>::nil())
            .both(
                std::make_optional<d<d<uint64_t>>>(
                    d<uint64_t>::cons(9, d<uint64_t>::nil()).wrap()),
                List<d<uint64_t>>::nil(),
                [](const d<uint64_t> &_x) { return _x.wrap(); });
    if (o.has_value()) {
      const d<d<uint64_t>> &n = *o;
      return h2(n) + l.length();
    } else {
      return 0;
    }
  }();
};
