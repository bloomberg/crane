#pragma once
/// @file
/// Crane bug: a method recursing twice over a shared-variant tree -- `sum`,
/// methodified and loopified -- saves the right child in its continuation frame
/// as an owning `crane::shared_box`, moves it into a local when the frame is
/// resumed, and pushes `CraneEnter{crane_raw(a2)}`: a pointer to the value held
/// inside that local, which goes out of scope at the end of the handler, before
/// the pushed frame is read. The result is right only as long as nothing reuses
/// the stack slot; AddressSanitizer, which this test is compiled with, reports
/// stack-use-after-scope.

#include "crane_variant.h"
#include "fn.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <cstdint>
#include <type_traits>
#include <utility>

template <typename A> struct List;

struct ListDef {
  /// seq computes the sequence of @p len contiguous integers that starts at
  /// @p start. For instance, `seq 2 3` is `2::3::4::nil`.
  static List<uint64_t> seq(uint64_t start, uint64_t len);
};

/// Polymorphic lists and some operations
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    crane::shared_box<List<A>> l;
  };

  using variant_t = crane::shared_variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, List<A> l) {
    return List<A>(
        Cons{std::move(a), crane::shared_box<List<A>>::make(std::move(l))});
  }

  // MANIPULATORS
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
      if (crane::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = crane::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }
};

struct LoopifyContBoxPointer {
  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      crane::shared_box<tree> a0;
      uint64_t a1;
      crane::shared_box<tree> a2;
    };

    using variant_t = crane::shared_variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(_v) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree leaf() { return tree(Leaf{}); }

    static tree node(tree a0, uint64_t a1, tree a2) {
      return tree(Node{crane::shared_box<tree>::make(std::move(a0)), a1,
                       crane::shared_box<tree>::make(std::move(a2))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t sum() const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of sum.
      struct _call {
        const tree *_self;
      };

      struct _after_first_sum {
        uint64_t k;
        const tree *r;
      };

      struct _after_second_sum {
        uint64_t k;
        uint64_t sum_result;
      };

      using _frame = std::variant<_call, _after_first_sum, _after_second_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (crane::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (crane::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[l, k, r] = crane::get<tree::Node>(_sv.v());
            _stack.emplace_back(_after_first_sum{k, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (crane::holds_alternative<_after_first_sum>(_popped)) {
          auto [k, r_ptr] = std::move(crane::get<_after_first_sum>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(_after_second_sum{k, _result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [k, sum_result] =
              std::move(crane::get<_after_second_sum>(_popped));
          _stack.pop_back();
          _result = sum_result + k + _result;
        }
      }
      return _result;
    }

    tree insert(uint64_t k) const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of insert.
      struct _call {
        const tree *_self;
      };

      struct _after_insert {
        uint64_t k_;
        crane::shared_box<tree> r;
      };

      struct _after_insert_in_true {
        crane::shared_box<tree> l;
        uint64_t k_;
      };

      using _frame = std::variant<_call, _after_insert, _after_insert_in_true>;
      tree _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (crane::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (crane::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = tree::node(tree::leaf(), k, tree::leaf());
          } else {
            const auto &[l, k_, r] = crane::get<tree::Node>(_sv.v());
            if (k < k_) {
              _stack.emplace_back(_after_insert{k_, r});
              _stack.emplace_back(_call{l.get()});
            } else if (k_ < k) {
              _stack.emplace_back(_after_insert_in_true{l, k_});
              _stack.emplace_back(_call{r.get()});
            } else {
              _result = *_self;
            }
          }
        } else if (crane::holds_alternative<_after_insert>(_popped)) {
          auto [k_, r] = std::move(crane::get<_after_insert>(_popped));
          _stack.pop_back();
          _result = tree::node(std::move(_result), k_, *r);
        } else {
          auto [l, k_] = std::move(crane::get<_after_insert_in_true>(_popped));
          _stack.pop_back();
          _result = tree::node(*l, k_, std::move(_result));
        }
      }
      return _result;
    }

    template <typename P, typename F1> P tree_rec(P f, F1 &&f0) const {
      return this->template tree_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P tree_rect(P f, F1 &&f0) const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of tree_rect.
      struct _call {
        const tree *_self;
      };

      struct _after_first_tree_rect {
        crane::shared_box<tree> t0;
        uint64_t n;
        const tree *t1;
      };

      struct _after_second_tree_rect {
        crane::shared_box<tree> t0;
        uint64_t n;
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
        if (crane::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (crane::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[t0, n, t1] = crane::get<tree::Node>(_sv.v());
            _stack.emplace_back(_after_first_tree_rect{t0, n, t1.get()});
            _stack.emplace_back(_call{t0.get()});
          }
        } else if (crane::holds_alternative<_after_first_tree_rect>(_popped)) {
          auto [t0, n, t1_ptr] =
              std::move(crane::get<_after_first_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t1 = *t1_ptr;
          _stack.emplace_back(_after_second_tree_rect{std::move(t0), n, &t1,
                                                      std::move(_result)});
          _stack.emplace_back(_call{t1_ptr});
        } else {
          auto [t0, n, t1_ptr, tree_rect_result] =
              std::move(crane::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t1 = *t1_ptr;
          _result =
              f0(*t0, std::move(tree_rect_result), n, t1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static tree build(uint64_t n);

  /// Read through a closure, which is what makes LoopifyContBoxPointer::sum a
  /// method.
  struct reader {
    // DATA
    crane::fn<uint64_t(uint64_t)> a0;

    // ACCESSORS
    reader clone() const { return {a0}; }

    // CREATORS
    static reader reader0(crane::fn<uint64_t(uint64_t)> a0) {
      return {std::move(a0)};
    }

    uint64_t read(uint64_t x) const {
      const auto &[f] = *this;
      return f(x);
    }

    template <typename P, typename F0> P reader_rec(F0 &&f) const {
      return this->template reader_rect<P>(f);
    }

    template <typename P, typename F0>
      requires std::is_invocable_r_v<P, F0 &,
                                     const crane::fn<uint64_t(uint64_t)> &>
    P reader_rect(F0 &&f) const {
      const auto &[n] = *this;
      return f(n);
    }
  };

  static reader read_with(tree t);
  static inline const uint64_t total = read_with(build(20)).read(UINT64_C(0));
};
