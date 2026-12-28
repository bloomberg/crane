#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct NestedInductiveNoDrain {
  template <typename A> struct lst {
    // TYPES
    struct Nil {};

    struct Cons {
      A a0;
      std::shared_ptr<lst<A>> a1;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    lst() {}

    explicit lst(Nil _v) : v_(_v) {}

    explicit lst(Cons _v) : v_(std::move(_v)) {}

    static lst<A> nil() { return lst<A>(Nil{}); }

    static lst<A> cons(A a0, crane::shared_child_slot<lst<A>> a1) {
      return lst<A>(Cons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~lst() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<lst<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<lst<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    lst(const lst &) = default;
    lst &operator=(const lst &) = default;
    lst(lst &&) = default;
    lst &operator=(lst &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename T1, typename F> T1 lst_rec(T1 nil0, F &&cons0) const {
      return this->template lst_rect<T1>(std::move(nil0), cons0);
    }

    template <typename T1, typename F> T1 lst_rect(T1 nil0, F &&cons0) const {
      const lst<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const lst<A> *_self;
      };

      struct _after_lst_rect {
        A a;
        std::shared_ptr<lst<A>> l0;
      };

      using _frame = std::variant<_call, _after_lst_rect>;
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
          } else {
            const auto &[a, l0] = std::get<Cons>(_self->v());
            _stack.emplace_back(_after_lst_rect{a, l0});
            _stack.emplace_back(_call{l0.get()});
          }
        } else {
          auto [a, l0] = std::move(std::get<_after_lst_rect>(_popped));
          _stack.pop_back();
          _result = cons0(a, *l0, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct tree {
    // TYPES
    struct Node {
      uint64_t a0;
      std::shared_ptr<lst<tree>> a1;
    };

    using variant_t = std::variant<Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree node(uint64_t a0, lst<tree> a1) {
      return tree(Node{a0, std::make_shared<lst<tree>>(std::move(a1))});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a1.get();
            while (std::holds_alternative<lst<tree>::Cons>(_lp->v())) {
              auto &_lc = std::get<lst<tree>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<tree>(std::move(_lc.a0)));
              if (_lc.a1 && _lc.a1.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.a1.get();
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

    tree(const tree &) = default;
    tree &operator=(const tree &) = default;
    tree(tree &&) = default;
    tree &operator=(tree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t tsum() const {
      const auto &[x, l] = std::get<Node>(this->v());
      uint64_t _tmp3;
      auto go0 = [&](const lst<tree> &m) -> uint64_t {
        // _stack holds the calls still to run and the work left after each.
        struct _call {
          const lst<tree> *m;
        };

        struct _after_go0 {
          uint64_t _tmp2;
        };

        using _frame = std::variant<_call, _after_go0>;
        uint64_t _result{};
        crane::nested_stack<_frame> _stack;
        _stack.emplace_back(_call{&m});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            const lst<tree> &m = *std::get<_call>(_popped).m;
            _stack.pop_back();
            if (std::holds_alternative<lst<tree>::Nil>(m.v())) {
              _result = 0;
            } else {
              const auto &[u, r] = std::get<lst<tree>::Cons>(m.v());
              _stack.emplace_back(_after_go0{u.tsum()});
              _stack.emplace_back(_call{r.get()});
            }
          } else {
            auto [_tmp2_saved] = std::move(std::get<_after_go0>(_popped));
            _stack.pop_back();
            _result = _tmp2_saved + _result;
          }
        }
        return _result;
      };
      _tmp3 = go0(*l);
      return x + _tmp3;
    }

    tree spine(uint64_t n) const {
      tree _self_store;
      const tree *cur = this;
      while (n != 0) {
        _self_store = tree::node(n, lst<tree>::cons(*cur, lst<tree>::nil()));
        cur = &_self_store;
        --n;
      }
      return *cur;
    }

    template <typename P, typename F> P tree_rec(F &&node0) const {
      return this->template tree_rect<P>(node0);
    }

    template <typename P, typename F> P tree_rect(F &&node0) const {
      const auto &[n, l] = std::get<Node>(this->v());
      return node0(n, *l);
    }
  };

  static uint64_t go(uint64_t n);
};
