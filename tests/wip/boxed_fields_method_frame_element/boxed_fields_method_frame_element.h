#pragma once
/// @file
/// Crane bug: compile error, "cannot initialize a member subobject of type
/// 'const d *' with an rvalue of type 'const crane::field\<d\> *'". Under
/// `BoxedFields`, `f` is a member function of `d` and runs on a frame stack;
/// the frame for the work left after the inner call of `f x (f x a)` saves the
/// address of the list's element as it is stored, boxed:
/// _stack.emplace_back(_after_first_f{\&x});
/// _stack.emplace_back(_call{\&crane::unbox(x), ..}); where the call's own
/// frame unboxes it. The type `e` must come first: without it `f` is a function
/// outside `d`, and compiles. Next to `loopify_boxed_rose_fold`, which unboxes
/// and lacks the `&`. Found by cranefuzz round 55 (FZ_ADT). Expected: compiles;
/// `t = 5`.

#include "crane_fn.h"
#include "field.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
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
};

struct BoxedFieldsMethodFrameElement {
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

    template <typename P, typename G> P e_rec(P e0, G &&f0) const {
      return this->template e_rect<P>(std::move(e0), f0);
    }

    template <typename P, typename G>
      requires std::is_invocable_r_v<P, G &, const uint64_t &>
    P e_rect(P e0, G &&f0) const {
      if (std::holds_alternative<E0>(this->v())) {
        return e0;
      }
      const auto &[n] = std::get<F>(this->v());
      return f0(n);
    }
  };

  struct d {
    // TYPES
    struct K0 {};

    struct K1 {
      std::shared_ptr<List<d>> a0;
    };

    using variant_t = std::variant<K0, K1>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    d() {}

    explicit d(K0 _v) : v_(_v) {}

    explicit d(K1 _v) : v_(std::move(_v)) {}

    static d k0() { return d(K0{}); }

    static d k1(List<d> a0) {
      return d(K1{std::make_shared<List<d>>(std::move(a0))});
    }

    // MANIPULATORS
    ~d() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<K0>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<d>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<K1>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a0.get();
            while (std::holds_alternative<List<d>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<d>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<d>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
              } else {
                break;
              }
            }
            _alt->a0.reset();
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

    uint64_t f(uint64_t a) const {
      const d *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const d *_self;
        uint64_t a;
      };

      struct _after_first_f {
        const d *x;
      };

      using _frame = std::variant<_call, _after_first_f>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, a});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, a] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<K0>(_self->v())) {
            _result = a + 1;
          } else {
            const auto &[l] = std::get<K1>(_self->v());
            if (std::holds_alternative<List<d>::Nil>(l->v())) {
              _result = a;
            } else {
              const auto &[x, _] = std::get<List<d>::Cons>(l->v());
              _stack.emplace_back(_after_first_f{&x});
              _stack.emplace_back(_call{&crane::unbox(x), a});
            }
          }
        } else {
          const d &x = *std::get<_after_first_f>(_popped).x;
          _stack.pop_back();
          _stack.emplace_back(_call{&crane::unbox(x), _result});
        }
      }
      return _result;
    }

    template <typename P, typename F> P d_rec(P k0, F &&k1) const {
      return this->template d_rect<P>(std::move(k0), k1);
    }

    template <typename P, typename F> P d_rect(P k0, F &&k1) const {
      if (std::holds_alternative<K0>(this->v())) {
        return k0;
      }
      const auto &[l] = std::get<K1>(this->v());
      return k1(*l);
    }
  };

  static inline const uint64_t t =
      d::k1(List<d>::cons(d::k0(), List<d>::nil())).f(3);
};
