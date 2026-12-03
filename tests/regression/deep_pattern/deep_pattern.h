#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct DeepPattern {
  struct tree {
    // TYPES
    struct Leaf {
      uint64_t a0;
    };

    struct Node {
      std::shared_ptr<tree> a0;
      std::shared_ptr<tree> a1;
    };

    using variant_t = std::variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(std::move(_v)) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree leaf(uint64_t a0) { return tree(Leaf{a0}); }

    static tree node(crane::shared_child_slot<tree> a0,
                     crane::shared_child_slot<tree> a1) {
      return tree(Node{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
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

    uint64_t nested_let_match() const {
      if (std::holds_alternative<Leaf>(this->v())) {
        const auto &[n] = std::get<Leaf>(this->v());
        return n;
      } else {
        const auto &[l, r] = std::get<Node>(this->v());
        uint64_t a = [&]() {
          if (std::holds_alternative<Node>(l->v())) {
            return UINT64_C(0);
          }
          const auto &[x] = std::get<Leaf>(l->v());
          return x;
        }();
        uint64_t b = [&]() {
          if (std::holds_alternative<Node>(r->v())) {
            return UINT64_C(0);
          }
          const auto &[y] = std::get<Leaf>(r->v());
          return y;
        }();
        uint64_t c = a + b;
        uint64_t d = c * 2;
        return d + 1;
      }
    }

    uint64_t conditional_match(uint64_t target) const {
      if (std::holds_alternative<Leaf>(this->v())) {
        const auto &[n] = std::get<Leaf>(this->v());
        if (n == target) {
          return 100;
        }
        return n;
      } else {
        const auto &[l, _] = std::get<Node>(this->v());
        if (this->has_value(target)) {
          return 200;
        }
        if (std::holds_alternative<Node>(l->v())) {
          return 0;
        }
        const auto &[a] = std::get<Leaf>(l->v());
        return a;
      }
    }

    bool has_value(uint64_t target) const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
      };

      struct _after_first_has_value {
        const tree *r;
      };

      struct _after_second_has_value {
        bool has_value_result;
      };

      using _frame =
          std::variant<_call, _after_first_has_value, _after_second_has_value>;
      bool _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Leaf>(_self->v())) {
            const auto &[n] = std::get<Leaf>(_self->v());
            _result = n == target;
          } else {
            const auto &[l, r] = std::get<Node>(_self->v());
            _stack.emplace_back(_after_first_has_value{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_has_value>(_popped)) {
          auto [r_ptr] = std::move(std::get<_after_first_has_value>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(_after_second_has_value{_result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [has_value_result] =
              std::move(std::get<_after_second_has_value>(_popped));
          _stack.pop_back();
          _result = has_value_result || _result;
        }
      }
      return _result;
    }

    tree as_pattern_test() const { return *this; }

    uint64_t wildcard_with_bindings() const {
      if (std::holds_alternative<Leaf>(this->v())) {
        const auto &[n] = std::get<Leaf>(this->v());
        return n;
      } else {
        const auto &[l, r] = std::get<Node>(this->v());
        uint64_t x = [&]() {
          if (std::holds_alternative<Node>(l->v())) {
            return UINT64_C(0);
          }
          const auto &[a] = std::get<Leaf>(l->v());
          return a;
        }();
        uint64_t y = [&]() {
          if (std::holds_alternative<Node>(r->v())) {
            return UINT64_C(0);
          }
          const auto &[b] = std::get<Leaf>(r->v());
          return b;
        }();
        return x + y;
      }
    }

    uint64_t multi_constructor(const tree &t2) const {
      if (std::holds_alternative<Leaf>(this->v())) {
        const auto &[a] = std::get<Leaf>(this->v());
        if (std::holds_alternative<Leaf>(t2.v())) {
          const auto &[b] = std::get<Leaf>(t2.v());
          return a + b;
        } else {
          const auto &[t, _] = std::get<Node>(t2.v());
          if (std::holds_alternative<Node>(t->v())) {
            return 0;
          } else {
            const auto &[b] = std::get<Leaf>(t->v());
            return a + b;
          }
        }
      } else {
        const auto &[t, t0] = std::get<Node>(this->v());
        if (std::holds_alternative<Node>(t->v())) {
          return 0;
        } else {
          const auto &[a] = std::get<Leaf>(t->v());
          if (std::holds_alternative<Node>(t0->v())) {
            if (std::holds_alternative<Node>(t2.v())) {
              return 0;
            } else {
              const auto &[b] = std::get<Leaf>(t2.v());
              return a + b;
            }
          } else {
            const auto &[b] = std::get<Leaf>(t0->v());
            if (std::holds_alternative<Leaf>(t2.v())) {
              const auto &[b0] = std::get<Leaf>(t2.v());
              return a + b0;
            } else {
              const auto &[t3, t4] = std::get<Node>(t2.v());
              if (std::holds_alternative<Node>(t3->v())) {
                return 0;
              }
              const auto &[c] = std::get<Leaf>(t3->v());
              if (std::holds_alternative<Node>(t4->v())) {
                return 0;
              }
              const auto &[d] = std::get<Leaf>(t4->v());
              return a + b + c + d;
            }
          }
        }
      }
    }

    uint64_t deep_match() const {
      if (std::holds_alternative<Leaf>(this->v())) {
        const auto &[n] = std::get<Leaf>(this->v());
        return n;
      } else {
        const auto &[t0, t1] = std::get<Node>(this->v());
        if (std::holds_alternative<Leaf>(t0->v())) {
          const auto &[a] = std::get<Leaf>(t0->v());
          if (std::holds_alternative<Leaf>(t1->v())) {
            const auto &[b] = std::get<Leaf>(t1->v());
            return a + b;
          } else {
            const auto &[t2, t3] = std::get<Node>(t1->v());
            if (std::holds_alternative<Node>(t2->v())) {
              return 0;
            } else {
              const auto &[b] = std::get<Leaf>(t2->v());
              if (std::holds_alternative<Node>(t3->v())) {
                return 0;
              } else {
                const auto &[c] = std::get<Leaf>(t3->v());
                return a + b + c;
              }
            }
          }
        } else {
          const auto &[t2, t3] = std::get<Node>(t0->v());
          if (std::holds_alternative<Leaf>(t2->v())) {
            const auto &[a] = std::get<Leaf>(t2->v());
            if (std::holds_alternative<Node>(t3->v())) {
              return 0;
            } else {
              const auto &[b] = std::get<Leaf>(t3->v());
              if (std::holds_alternative<Leaf>(t1->v())) {
                const auto &[c] = std::get<Leaf>(t1->v());
                return a + b + c;
              } else {
                const auto &[t4, t5] = std::get<Node>(t1->v());
                if (std::holds_alternative<Node>(t4->v())) {
                  return 0;
                } else {
                  const auto &[c] = std::get<Leaf>(t4->v());
                  if (std::holds_alternative<Node>(t5->v())) {
                    return 0;
                  } else {
                    const auto &[d] = std::get<Leaf>(t5->v());
                    return a + b + c + d;
                  }
                }
              }
            }
          } else {
            const auto &[t4, t5] = std::get<Node>(t2->v());
            if (std::holds_alternative<Node>(t4->v())) {
              return 0;
            } else {
              const auto &[a] = std::get<Leaf>(t4->v());
              if (std::holds_alternative<Node>(t5->v())) {
                return 0;
              } else {
                const auto &[b] = std::get<Leaf>(t5->v());
                if (std::holds_alternative<Node>(t3->v())) {
                  return 0;
                } else {
                  const auto &[c] = std::get<Leaf>(t3->v());
                  if (std::holds_alternative<Node>(t1->v())) {
                    return 0;
                  } else {
                    const auto &[d] = std::get<Leaf>(t1->v());
                    return a + b + c + d;
                  }
                }
              }
            }
          }
        }
      }
    }

    template <typename P, typename F, typename G>
    P tree_rec(F &&leaf, G &&node) const {
      return this->template tree_rect<P>(leaf, node);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P tree_rect(F &&leaf, G &&node) const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
      };

      struct _after_first_tree_rect {
        std::shared_ptr<tree> t0;
        const tree *t1;
      };

      struct _after_second_tree_rect {
        std::shared_ptr<tree> t0;
        const tree *t1;
        P tree_rect_result;
      };

      using _frame =
          std::variant<_call, _after_first_tree_rect, _after_second_tree_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Leaf>(_self->v())) {
            const auto &[n] = std::get<Leaf>(_self->v());
            _result = leaf(n);
          } else {
            const auto &[t0, t1] = std::get<Node>(_self->v());
            _stack.emplace_back(_after_first_tree_rect{t0, t1.get()});
            _stack.emplace_back(_call{t0.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
          auto [t0, t1_ptr] =
              std::move(std::get<_after_first_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t1 = *t1_ptr;
          _stack.emplace_back(
              _after_second_tree_rect{std::move(t0), &t1, std::move(_result)});
          _stack.emplace_back(_call{t1_ptr});
        } else {
          const tree &t1 = *std::get<_after_second_tree_rect>(_popped).t1;
          auto [t0, _, tree_rect_result] =
              std::move(std::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          _result =
              node(*t0, std::move(tree_rect_result), t1, std::move(_result));
        }
      }
      return _result;
    }
  };

  template <typename A> struct list {
    // TYPES
    struct Nil {};

    struct Cons {
      A a0;
      std::shared_ptr<list<A>> a1;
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

    static list<A> nil() { return list<A>(Nil{}); }

    static list<A> cons(A a0, crane::shared_child_slot<list<A>> a1) {
      return list<A>(Cons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~list() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<list<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<list<A>> _cur = _next(v_mut());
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

    template <typename T1, typename F> T1 list_rec(T1 nil0, F &&cons0) const {
      return this->template list_rect<T1>(std::move(nil0), cons0);
    }

    template <typename T1, typename F> T1 list_rect(T1 nil0, F &&cons0) const {
      const list<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const list<A> *_self;
      };

      struct _after_list_rect {
        A a;
        std::shared_ptr<list<A>> l0;
      };

      using _frame = std::variant<_call, _after_list_rect>;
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
            _stack.emplace_back(_after_list_rect{a, l0});
            _stack.emplace_back(_call{l0.get()});
          }
        } else {
          auto [a, l0] = std::move(std::get<_after_list_rect>(_popped));
          _stack.pop_back();
          _result = cons0(a, *l0, std::move(_result));
        }
      }
      return _result;
    }
  };

  static uint64_t list_deep_match(const list<tree> &l);
  static inline const uint64_t test1 =
      tree::node(tree::leaf(1), tree::leaf(2)).deep_match();
  static inline const uint64_t test2 =
      tree::leaf(5).multi_constructor(tree::leaf(10));
};
