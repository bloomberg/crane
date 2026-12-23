#pragma once
/// @file
/// Crane bug: compile error, "no viable conversion from 'const rose' to 'const
/// rose *'". Under `Loopify` and `BoxedFields`, a function over a rose tree
/// whose recursive call is on the elements of the `list rose` field pushes the
/// element itself where the frame holds a pointer:
/// _stack.emplace_back(_call{crane::unbox(b)}); with no `&`. `fold_left`
/// (`sum`), `map` (`mirror`) and a nested fixpoint (`size`) all fail; either
/// flag alone is right. Found by cranefuzz round 55 (FZ_ADT). Expected:
/// compiles; `t_sum = 6`, `t_mirror = 13`, `t_size = 3`.

#include "crane_fn.h"
#include "field.h"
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
    crane::field<A> a;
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
    return List<A>(Cons{crane::field<A>(std::move(a)), l.take()});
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

  List<A> rev() const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_rev {
      A x;
    };

    using _frame = std::variant<_call, _after_rev>;
    List<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = List<A>::nil();
        } else {
          const auto &[x, l_] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_rev{x});
          _stack.emplace_back(_call{l_.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_rev>(_popped));
        _stack.pop_back();
        _result = _result.app(List<A>::cons(crane::unbox(x), List<A>::nil()));
      }
    }
    return _result;
  }

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(crane::unbox(a), nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct LoopifyBoxedRoseFold {
  struct rose {
    // TYPES
    struct R {
      uint64_t a0;
      std::shared_ptr<List<rose>> a1;
    };

    using variant_t = std::variant<R>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    rose() {}

    explicit rose(R _v) : v_(std::move(_v)) {}

    static rose r(uint64_t a0, List<rose> a1) {
      return rose(R{a0, std::make_shared<List<rose>>(std::move(a1))});
    }

    // MANIPULATORS
    ~rose() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<std::shared_ptr<rose>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<R>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a1.get();
            while (std::holds_alternative<List<rose>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<rose>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<rose>(std::move(_lc.a)));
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

    rose(const rose &) = default;
    rose &operator=(const rose &) = default;
    rose(rose &&) = default;
    rose &operator=(rose &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F> static P rose_rect(F &&r, const rose &r0) {
    const auto &[n, l] = std::get<rose::R>(r0.v());
    return r(n, *l);
  }

  template <typename P, typename F> static P rose_rec(F &&r, const rose &r0) {
    return rose_rect<P>(r, r0);
  }

  static uint64_t sum(const rose &r);
  static rose mirror(const rose &r);
  static uint64_t size(const rose &r);
  static inline const rose v = rose::r(
      1,
      List<rose>::cons(
          rose::r(2, List<rose>::nil()),
          List<rose>::cons(rose::r(3, List<rose>::nil()), List<rose>::nil())));
  static inline const uint64_t t_sum = sum(v);
  static inline const uint64_t t_mirror = []() {
    auto &&_sv = mirror(v);
    const auto &[n, l] = std::get<rose::R>(_sv.v());
    if (std::holds_alternative<List<rose>::Nil>(l->v())) {
      return UINT64_C(0);
    } else {
      const auto &[r, _] = std::get<List<rose>::Cons>(l->v());
      auto &&_sv1 = crane::unbox(r);
      const auto &[m, _] = std::get<rose::R>(_sv1.v());
      return n * 10 + m;
    }
  }();
  static inline const uint64_t t_size = size(v);
};
