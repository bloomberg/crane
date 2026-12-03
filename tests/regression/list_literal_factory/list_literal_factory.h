#pragma once
/// @file
/// A list written out in full is built by its inductive's list factory,
/// `T::of({...})`, for a list-shaped inductive whose constructor holds the
/// element first (a list) or the rest first (a snoc list). A chain of fewer
/// than three elements, or one holding a variable, is left as it is written.
/// The factory is generated only on the inductives built so.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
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

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }
};

struct ListLiteralFactory {
  struct seq {
    // TYPES
    struct Done {};

    struct More {
      uint64_t a0;
      std::shared_ptr<seq> a1;
    };

    using variant_t = std::variant<Done, More>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    seq() {}

    explicit seq(Done _v) : v_(_v) {}

    explicit seq(More _v) : v_(std::move(_v)) {}

    static seq done() { return seq(Done{}); }

    static seq more(uint64_t a0, crane::shared_child_slot<seq> a1) {
      return seq(More{a0, a1.take()});
    }

    static seq of(std::initializer_list<uint64_t> xs) {
      seq l = seq::done();
      for (auto &x : std::views::reverse(xs)) {
        l = seq::more(x, std::move(l));
      }
      return l;
    }

    // MANIPULATORS
    ~seq() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<seq> {
        if (auto *_alt = std::get_if<More>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<seq> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    seq(const seq &) = default;
    seq &operator=(const seq &) = default;
    seq(seq &&) = default;
    seq &operator=(seq &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// The elements in order, each weighted by its position from 1.
    uint64_t seq_weighted(uint64_t k) const {
      const seq *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const seq *_self;
        uint64_t k;
      };

      struct _after_seq_weighted {
        uint64_t k;
        uint64_t n;
      };

      using _frame = std::variant<_call, _after_seq_weighted>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, k});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, k] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Done>(_self->v())) {
            _result = 0;
          } else {
            const auto &[n, r] = std::get<More>(_self->v());
            _stack.emplace_back(_after_seq_weighted{k, n});
            _stack.emplace_back(_call{r.get(), k + 1});
          }
        } else {
          auto [k, n] = std::move(std::get<_after_seq_weighted>(_popped));
          _stack.pop_back();
          _result = k * n + _result;
        }
      }
      return _result;
    }

    uint64_t seq_sum() const {
      const seq *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const seq *_self;
      };

      struct _after_seq_sum {
        uint64_t n;
      };

      using _frame = std::variant<_call, _after_seq_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Done>(_self->v())) {
            _result = 0;
          } else {
            const auto &[n, r] = std::get<More>(_self->v());
            _stack.emplace_back(_after_seq_sum{n});
            _stack.emplace_back(_call{r.get()});
          }
        } else {
          auto [n] = std::move(std::get<_after_seq_sum>(_popped));
          _stack.pop_back();
          _result = n + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F> P seq_rec(P done, F &&more) const {
      return this->template seq_rect<P>(std::move(done), more);
    }

    template <typename P, typename F> P seq_rect(P done, F &&more) const {
      const seq *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const seq *_self;
      };

      struct _after_seq_rect {
        uint64_t n;
        std::shared_ptr<seq> s0;
      };

      using _frame = std::variant<_call, _after_seq_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Done>(_self->v())) {
            _result = done;
          } else {
            const auto &[n, s0] = std::get<More>(_self->v());
            _stack.emplace_back(_after_seq_rect{n, s0});
            _stack.emplace_back(_call{s0.get()});
          }
        } else {
          auto [n, s0] = std::move(std::get<_after_seq_rect>(_popped));
          _stack.pop_back();
          _result = more(n, *s0, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct rseq {
    // TYPES
    struct Start {};

    struct Then {
      std::shared_ptr<rseq> a0;
      uint64_t a1;
    };

    using variant_t = std::variant<Start, Then>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    rseq() {}

    explicit rseq(Start _v) : v_(_v) {}

    explicit rseq(Then _v) : v_(std::move(_v)) {}

    static rseq start() { return rseq(Start{}); }

    static rseq then(crane::shared_child_slot<rseq> a0, uint64_t a1) {
      return rseq(Then{a0.take(), a1});
    }

    static rseq of(std::initializer_list<uint64_t> xs) {
      rseq l = rseq::start();
      for (auto &x : xs) {
        l = rseq::then(std::move(l), x);
      }
      return l;
    }

    // MANIPULATORS
    ~rseq() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<rseq> {
        if (auto *_alt = std::get_if<Then>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a0);
          }
        }
        return nullptr;
      };
      std::shared_ptr<rseq> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    rseq(const rseq &) = default;
    rseq &operator=(const rseq &) = default;
    rseq(rseq &&) = default;
    rseq &operator=(rseq &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F> P rseq_rec(P start, F &&then) const {
      return this->template rseq_rect<P>(std::move(start), then);
    }

    template <typename P, typename F> P rseq_rect(P start, F &&then) const {
      const rseq *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const rseq *_self;
      };

      struct _after_rseq_rect {
        std::shared_ptr<rseq> r0;
        uint64_t n;
      };

      using _frame = std::variant<_call, _after_rseq_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Start>(_self->v())) {
            _result = start;
          } else {
            const auto &[r0, n] = std::get<Then>(_self->v());
            _stack.emplace_back(_after_rseq_rect{r0, n});
            _stack.emplace_back(_call{r0.get()});
          }
        } else {
          auto [r0, n] = std::move(std::get<_after_rseq_rect>(_popped));
          _stack.pop_back();
          _result = then(*r0, std::move(_result), n);
        }
      }
      return _result;
    }
  };

  /// A tree is not list-shaped: it gets no factory.
  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree> a0;
      uint64_t a1;
      std::shared_ptr<tree> a2;
    };

    using variant_t = std::variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(_v) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree leaf() { return tree(Leaf{}); }

    static tree node(crane::shared_child_slot<tree> a0, uint64_t a1,
                     crane::shared_child_slot<tree> a2) {
      return tree(Node{a0.take(), a1, a2.take()});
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
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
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

    template <typename P, typename F> P tree_rec(P leaf, F &&node) const {
      return this->template tree_rect<P>(std::move(leaf), node);
    }

    template <typename P, typename F> P tree_rect(P leaf, F &&node) const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
      };

      struct _after_first_tree_rect {
        std::shared_ptr<tree> t0;
        uint64_t n;
        const tree *t1;
      };

      struct _after_second_tree_rect {
        std::shared_ptr<tree> t0;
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
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Leaf>(_self->v())) {
            _result = leaf;
          } else {
            const auto &[t0, n, t1] = std::get<Node>(_self->v());
            _stack.emplace_back(_after_first_tree_rect{t0, n, t1.get()});
            _stack.emplace_back(_call{t0.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
          auto [t0, n, t1_ptr] =
              std::move(std::get<_after_first_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t1 = *t1_ptr;
          _stack.emplace_back(_after_second_tree_rect{std::move(t0), n, &t1,
                                                      std::move(_result)});
          _stack.emplace_back(_call{t1_ptr});
        } else {
          const tree &t1 = *std::get<_after_second_tree_rect>(_popped).t1;
          auto [t0, n, _, tree_rect_result] =
              std::move(std::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          _result =
              node(*t0, std::move(tree_rect_result), n, t1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static seq rseq_to_seq(const rseq &r, seq acc);
  static inline const seq long_seq = seq::of({1, 2, 3, 4, 5});
  static inline const seq short_seq = seq::more(7, seq::more(8, seq::done()));
  static inline const rseq long_rseq = rseq::of({1, 2, 3, 4});
  static inline const List<List<uint64_t>> nested = List<List<uint64_t>>::of(
      {List<uint64_t>::of({1, 2, 3}), List<uint64_t>::of({4, 5, 6}),
       List<uint64_t>::nil(), List<uint64_t>::of({7, 8, 9})});
  static seq with_var(uint64_t x);
  static inline const tree small_tree =
      tree::node(tree::leaf(), 1, tree::node(tree::leaf(), 2, tree::leaf()));
  static inline const uint64_t long_weighted = long_seq.seq_weighted(1);
  static inline const uint64_t rseq_weighted =
      rseq_to_seq(long_rseq, seq::done()).seq_weighted(1);
  static inline const uint64_t short_sum = short_seq.seq_sum();
  static uint64_t var_sum(uint64_t x);
  static inline const uint64_t nested_sum = nested.template fold_left<uint64_t>(
      [](uint64_t a, const List<uint64_t> &l) {
        return l.template fold_left<uint64_t>(
            [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
            a);
      },
      UINT64_C(0));
};
