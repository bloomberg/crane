#pragma once
/// @file
/// Crane bug: extraction of `f` stops with an anomaly, Crane: a declaration
/// reached the printer holding a capture that runs in place, which only a
/// lowered declaration may hold in ...f Under `Loopify`, `f` rebuilds a
/// constructor from its recursive call and from a match on the same field, one
/// branch of which gives the constructor's `option d` field back. A `list` of
/// the type itself fails alike (`g`); at `option nat` or `list nat` it
/// extracts. The anomaly is raised with and without `CRANE_CHECK_IR`. Found by
/// cranefuzz round 55 (FZ_ADT). Expected: extracts; `t = 1`, `t_list = 1`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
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

struct LoopifyMatchCaptureAnomaly {
  struct d {
    // TYPES
    struct E {};

    struct N {
      std::shared_ptr<d> a0;
      std::shared_ptr<std::optional<d>> a1;
    };

    using variant_t = std::variant<E, N>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    d() {}

    explicit d(E _v) : v_(_v) {}

    explicit d(N _v) : v_(std::move(_v)) {}

    static d e() { return d(E{}); }

    static d n(crane::shared_child_slot<d> a0, std::optional<d> a1) {
      return d(N{a0.take(), std::make_shared<std::optional<d>>(std::move(a1))});
    }

    // MANIPULATORS
    ~d() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<E>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<d>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<N>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            if (_alt->a1->has_value()) {
              _stack.push_back(std::make_shared<d>(std::move(*(*_alt->a1))));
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

    d f() const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<d> _root{};
      std::shared_ptr<d> *_write = nullptr;
      const d *cur = this;
      while (const auto *n = std::get_if<N>(&cur->v())) {
        const auto &[q, o] = *n;
        auto _cell =
            N(nullptr,
              std::make_shared<std::optional<d>>(
                  std::holds_alternative<E>(q->v()) ? std::optional<d>() : *o));
        d &_node = _write ? *(*_write = std::make_shared<d>(std::move(_cell)))
                          : _root.emplace(std::move(_cell));
        _write = &std::get<N>(_node.v_mut()).a0;
        cur = q.get();
      }
      auto _value = d::e();
      (_write ? *(*_write = std::make_shared<d>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }

    template <typename P, typename F> P d_rec(P e, F &&n) const {
      return this->template d_rect<P>(std::move(e), n);
    }

    template <typename P, typename F> P d_rect(P e, F &&n) const {
      const d *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const d *_self;
      };

      struct _after_d_rect {
        std::shared_ptr<d> d1;
        std::shared_ptr<std::optional<d>> o;
      };

      using _frame = std::variant<_call, _after_d_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<E>(_self->v())) {
            _result = e;
          } else {
            const auto &[d1, o] = std::get<N>(_self->v());
            _stack.emplace_back(_after_d_rect{d1, o});
            _stack.emplace_back(_call{d1.get()});
          }
        } else {
          auto [d1, o] = std::move(std::get<_after_d_rect>(_popped));
          _stack.pop_back();
          _result = n(*d1, std::move(_result), *o);
        }
      }
      return _result;
    }
  };

  static inline const uint64_t t = []() {
    auto &&_sv =
        d::n(d::n(d::e(), std::optional<d>()),
             std::make_optional<d>(d::e()))
            .f();
    if (std::holds_alternative<d::E>(_sv.v())) {
      return UINT64_C(2);
    } else {
      const auto &[_, o] = std::get<d::N>(_sv.v());
      if ((*o).has_value()) {
        return UINT64_C(1);
      } else {
        return UINT64_C(2);
      }
    }
  }();

  struct tr {
    // TYPES
    struct L {};

    struct B {
      std::shared_ptr<tr> a0;
      std::shared_ptr<List<tr>> a1;
    };

    using variant_t = std::variant<L, B>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tr() {}

    explicit tr(L _v) : v_(_v) {}

    explicit tr(B _v) : v_(std::move(_v)) {}

    static tr l() { return tr(L{}); }

    static tr b(crane::shared_child_slot<tr> a0, List<tr> a1) {
      return tr(B{a0.take(), std::make_shared<List<tr>>(std::move(a1))});
    }

    // MANIPULATORS
    ~tr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<L>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<tr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<B>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a1.get();
            while (std::holds_alternative<List<tr>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<tr>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<tr>(std::move(_lc.a)));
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

    tr(const tr &) = default;
    tr &operator=(const tr &) = default;
    tr(tr &&) = default;
    tr &operator=(tr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    tr g() const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<tr> _root{};
      std::shared_ptr<tr> *_write = nullptr;
      const tr *cur = this;
      while (const auto *b = std::get_if<B>(&cur->v())) {
        const auto &[q, o] = *b;
        auto _cell =
            B(nullptr, std::make_shared<List<tr>>(std::holds_alternative<L>(
                           q->v()) ? List<tr>::nil() : *o));
        tr &_node = _write ? *(*_write = std::make_shared<tr>(std::move(_cell)))
                           : _root.emplace(std::move(_cell));
        _write = &std::get<B>(_node.v_mut()).a0;
        cur = q.get();
      }
      auto _value = tr::l();
      (_write ? *(*_write = std::make_shared<tr>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }

    template <typename P, typename F> P tr_rec(P l, F &&b) const {
      return this->template tr_rect<P>(std::move(l), b);
    }

    template <typename P, typename F> P tr_rect(P l, F &&b) const {
      const tr *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tr *_self;
      };

      struct _after_tr_rect {
        std::shared_ptr<tr> t1;
        std::shared_ptr<List<tr>> l0;
      };

      using _frame = std::variant<_call, _after_tr_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<L>(_self->v())) {
            _result = l;
          } else {
            const auto &[t1, l0] = std::get<B>(_self->v());
            _stack.emplace_back(_after_tr_rect{t1, l0});
            _stack.emplace_back(_call{t1.get()});
          }
        } else {
          auto [t1, l0] = std::move(std::get<_after_tr_rect>(_popped));
          _stack.pop_back();
          _result = b(*t1, std::move(_result), *l0);
        }
      }
      return _result;
    }
  };

  static inline const uint64_t t_list = []() {
    auto &&_sv =
        tr::b(tr::b(tr::l(), List<tr>::nil()),
              List<tr>::cons(tr::l(), List<tr>::nil()))
            .g();
    if (std::holds_alternative<tr::L>(_sv.v())) {
      return UINT64_C(2);
    } else {
      const auto &[_, l] = std::get<tr::B>(_sv.v());
      if (std::holds_alternative<List<tr>::Nil>(l->v())) {
        return UINT64_C(2);
      } else {
        const auto &[_, l0] = std::get<List<tr>::Cons>(l->v());
        if (std::holds_alternative<List<tr>::Nil>(l0->v())) {
          return UINT64_C(1);
        } else {
          return UINT64_C(2);
        }
      }
    }
  }();
};
