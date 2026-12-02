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
      if (std::holds_alternative<tree::Leaf>(this->v())) {
        const auto &[n] = std::get<tree::Leaf>(this->v());
        return n;
      } else {
        const auto &[l, r] = std::get<tree::Node>(this->v());
        uint64_t a = [&]() {
          auto &&_sv0 = *l;
          if (std::holds_alternative<tree::Leaf>(_sv0.v())) {
            const auto &[x] = std::get<tree::Leaf>(_sv0.v());
            return x;
          } else {
            return UINT64_C(0);
          }
        }();
        uint64_t b = [&]() {
          auto &&_sv1 = *r;
          if (std::holds_alternative<tree::Leaf>(_sv1.v())) {
            const auto &[y] = std::get<tree::Leaf>(_sv1.v());
            return y;
          } else {
            return UINT64_C(0);
          }
        }();
        uint64_t c = a + b;
        uint64_t d = c * 2;
        return d + 1;
      }
    }

    uint64_t conditional_match(uint64_t target) const {
      if (std::holds_alternative<tree::Leaf>(this->v())) {
        const auto &[n] = std::get<tree::Leaf>(this->v());
        if (n == target) {
          return 100;
        }
        return n;
      } else {
        const auto &[l, _] = std::get<tree::Node>(this->v());
        if (this->has_value(target)) {
          return 200;
        }
        auto &&_sv0 = *l;
        if (std::holds_alternative<tree::Leaf>(_sv0.v())) {
          const auto &[a] = std::get<tree::Leaf>(_sv0.v());
          return a;
        } else {
          return 0;
        }
      }
    }

    bool has_value(uint64_t target) const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of has_value.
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
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            const auto &[n] = std::get<tree::Leaf>(_sv.v());
            _result = n == target;
          } else {
            const auto &[l, r] = std::get<tree::Node>(_sv.v());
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
      if (std::holds_alternative<tree::Leaf>(this->v())) {
        const auto &[n] = std::get<tree::Leaf>(this->v());
        return n;
      } else {
        const auto &[l, r] = std::get<tree::Node>(this->v());
        uint64_t x = [&]() {
          auto &&_sv0 = *l;
          if (std::holds_alternative<tree::Leaf>(_sv0.v())) {
            const auto &[a] = std::get<tree::Leaf>(_sv0.v());
            return a;
          } else {
            return UINT64_C(0);
          }
        }();
        uint64_t y = [&]() {
          auto &&_sv1 = *r;
          if (std::holds_alternative<tree::Leaf>(_sv1.v())) {
            const auto &[b] = std::get<tree::Leaf>(_sv1.v());
            return b;
          } else {
            return UINT64_C(0);
          }
        }();
        return x + y;
      }
    }

    uint64_t multi_constructor(const tree &t2) const {
      if (std::holds_alternative<tree::Leaf>(this->v())) {
        const auto &[a] = std::get<tree::Leaf>(this->v());
        if (std::holds_alternative<tree::Leaf>(t2.v())) {
          const auto &[b] = std::get<tree::Leaf>(t2.v());
          return a + b;
        } else {
          const auto &[t, _] = std::get<tree::Node>(t2.v());
          auto &&_sv1 = *t;
          if (std::holds_alternative<tree::Leaf>(_sv1.v())) {
            const auto &[b] = std::get<tree::Leaf>(_sv1.v());
            return a + b;
          } else {
            return 0;
          }
        }
      } else {
        const auto &[t, t0] = std::get<tree::Node>(this->v());
        auto &&_sv0 = *t;
        if (std::holds_alternative<tree::Leaf>(_sv0.v())) {
          const auto &[a] = std::get<tree::Leaf>(_sv0.v());
          auto &&_sv1 = *t0;
          if (std::holds_alternative<tree::Leaf>(_sv1.v())) {
            const auto &[b] = std::get<tree::Leaf>(_sv1.v());
            if (std::holds_alternative<tree::Leaf>(t2.v())) {
              const auto &[b0] = std::get<tree::Leaf>(t2.v());
              return a + b0;
            } else {
              const auto &[t3, t4] = std::get<tree::Node>(t2.v());
              auto &&_sv3 = *t3;
              if (std::holds_alternative<tree::Leaf>(_sv3.v())) {
                const auto &[c] = std::get<tree::Leaf>(_sv3.v());
                auto &&_sv4 = *t4;
                if (std::holds_alternative<tree::Leaf>(_sv4.v())) {
                  const auto &[d] = std::get<tree::Leaf>(_sv4.v());
                  return a + b + c + d;
                } else {
                  return 0;
                }
              } else {
                return 0;
              }
            }
          } else {
            if (std::holds_alternative<tree::Leaf>(t2.v())) {
              const auto &[b] = std::get<tree::Leaf>(t2.v());
              return a + b;
            } else {
              return 0;
            }
          }
        } else {
          return 0;
        }
      }
    }

    uint64_t deep_match() const {
      if (std::holds_alternative<tree::Leaf>(this->v())) {
        const auto &[n] = std::get<tree::Leaf>(this->v());
        return n;
      } else {
        const auto &[t0, t1] = std::get<tree::Node>(this->v());
        auto &&_sv0 = *t0;
        if (std::holds_alternative<tree::Leaf>(_sv0.v())) {
          const auto &[a] = std::get<tree::Leaf>(_sv0.v());
          auto &&_sv1 = *t1;
          if (std::holds_alternative<tree::Leaf>(_sv1.v())) {
            const auto &[b] = std::get<tree::Leaf>(_sv1.v());
            return a + b;
          } else {
            const auto &[t2, t3] = std::get<tree::Node>(_sv1.v());
            auto &&_sv2 = *t2;
            if (std::holds_alternative<tree::Leaf>(_sv2.v())) {
              const auto &[b] = std::get<tree::Leaf>(_sv2.v());
              auto &&_sv3 = *t3;
              if (std::holds_alternative<tree::Leaf>(_sv3.v())) {
                const auto &[c] = std::get<tree::Leaf>(_sv3.v());
                return a + b + c;
              } else {
                return 0;
              }
            } else {
              return 0;
            }
          }
        } else {
          const auto &[t2, t3] = std::get<tree::Node>(_sv0.v());
          auto &&_sv1 = *t2;
          if (std::holds_alternative<tree::Leaf>(_sv1.v())) {
            const auto &[a] = std::get<tree::Leaf>(_sv1.v());
            auto &&_sv2 = *t3;
            if (std::holds_alternative<tree::Leaf>(_sv2.v())) {
              const auto &[b] = std::get<tree::Leaf>(_sv2.v());
              auto &&_sv3 = *t1;
              if (std::holds_alternative<tree::Leaf>(_sv3.v())) {
                const auto &[c] = std::get<tree::Leaf>(_sv3.v());
                return a + b + c;
              } else {
                const auto &[t4, t5] = std::get<tree::Node>(_sv3.v());
                auto &&_sv4 = *t4;
                if (std::holds_alternative<tree::Leaf>(_sv4.v())) {
                  const auto &[c] = std::get<tree::Leaf>(_sv4.v());
                  auto &&_sv5 = *t5;
                  if (std::holds_alternative<tree::Leaf>(_sv5.v())) {
                    const auto &[d] = std::get<tree::Leaf>(_sv5.v());
                    return a + b + c + d;
                  } else {
                    return 0;
                  }
                } else {
                  return 0;
                }
              }
            } else {
              return 0;
            }
          } else {
            const auto &[t4, t5] = std::get<tree::Node>(_sv1.v());
            auto &&_sv2 = *t4;
            if (std::holds_alternative<tree::Leaf>(_sv2.v())) {
              const auto &[a] = std::get<tree::Leaf>(_sv2.v());
              auto &&_sv3 = *t5;
              if (std::holds_alternative<tree::Leaf>(_sv3.v())) {
                const auto &[b] = std::get<tree::Leaf>(_sv3.v());
                auto &&_sv4 = *t3;
                if (std::holds_alternative<tree::Leaf>(_sv4.v())) {
                  const auto &[c] = std::get<tree::Leaf>(_sv4.v());
                  auto &&_sv5 = *t1;
                  if (std::holds_alternative<tree::Leaf>(_sv5.v())) {
                    const auto &[d] = std::get<tree::Leaf>(_sv5.v());
                    return a + b + c + d;
                  } else {
                    return 0;
                  }
                } else {
                  return 0;
                }
              } else {
                return 0;
              }
            } else {
              return 0;
            }
          }
        }
      }
    }

    template <typename P, typename F0, typename F1>
    P tree_rec(F0 &&f, F1 &&f0) const {
      return this->template tree_rect<P>(f, f0);
    }

    template <typename P, typename F0, typename F1>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P tree_rect(F0 &&f, F1 &&f0) const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of tree_rect.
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
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            const auto &[n] = std::get<tree::Leaf>(_sv.v());
            _result = f(n);
          } else {
            const auto &[t0, t1] = std::get<tree::Node>(_sv.v());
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
          auto [t0, t1_ptr, tree_rect_result] =
              std::move(std::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t1 = *t1_ptr;
          _result =
              f0(*t0, std::move(tree_rect_result), t1, std::move(_result));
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

    template <typename T1, typename F1> T1 list_rec(T1 f, F1 &&f0) const {
      return this->template list_rect<T1>(std::move(f), f0);
    }

    template <typename T1, typename F1> T1 list_rect(T1 f, F1 &&f0) const {
      const list<A> *_self = this;

      // Explicit stack for the non-tail recursion of list_rect.
      struct _call {
        const list<A> *_self;
      };

      struct _after_list_rect {
        A y;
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
          auto &&_sv = *_self;
          if (std::holds_alternative<typename list<A>::Nil>(_sv.v())) {
            _result = f;
          } else {
            const auto &[y, l0] = std::get<typename list<A>::Cons>(_sv.v());
            _stack.emplace_back(_after_list_rect{y, l0});
            _stack.emplace_back(_call{l0.get()});
          }
        } else {
          auto [y, l0] = std::move(std::get<_after_list_rect>(_popped));
          _stack.pop_back();
          _result = f0(y, *l0, std::move(_result));
        }
      }
      return _result;
    }
  };

  static uint64_t list_deep_match(const list<tree> &l);
  static inline const uint64_t test1 =
      tree::node(tree::leaf(UINT64_C(1)), tree::leaf(UINT64_C(2))).deep_match();
  static inline const uint64_t test2 =
      tree::leaf(UINT64_C(5)).multi_constructor(tree::leaf(UINT64_C(10)));
};
