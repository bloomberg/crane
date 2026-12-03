#pragma once
/// @file
/// Crane bug: where a loopified function's continuation frame saves a child it
/// will recurse into as an owning copy, the handler that resumes the frame
/// moves the copy into a local and pushes a pointer into that local, which dies
/// when the handler returns, before the pushed frame is read. AddressSanitizer,
/// which this test is compiled with, reports stack-use-after-scope. A child the
/// frame can save as a pointer into the tree being walked is fine (see
/// `regression/loopify_cont_box_pointer`); the frame falls back to an owning
/// copy, and the push does not follow,
/// - in `sz`, where the child `b` comes out of a `std::pair` field (the
/// `Mapping.Std` representation of `prod`): `sz` is a method -- the closure in
/// `read_with` makes it one -- the frame saves `t b`, and the push is
/// `CraneEnter{&b}`;
/// - in `subs`, where a closure captures the sibling `l`: the frame saves both
/// children as `crane::shared_box`es, and the push is
/// `CraneEnter{crane_raw(a2)}` of the local copy, whose value a shared box
/// holds inline.

#include "crane_variant.h"
#include "fn.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>

/// Polymorphic lists and some operations.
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = crane::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    crane::shared_box<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = crane::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node = _write ? *(*_write = crane::shared_box<List<A>>::make(
                                      std::move(_cell)))
                              : _root.emplace(std::move(_cell));
      _write = &crane::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = crane::shared_box<List<A>>::make(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct LoopifyOwnedChildPointer {
  struct t {
    // TYPES
    struct N {
      uint64_t a0;
      std::shared_ptr<std::pair<t, t>> a1;
    };

    struct E {};

    using variant_t = crane::shared_variant<N, E>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    t() {}

    explicit t(N _v) : v_(std::move(_v)) {}

    explicit t(E _v) : v_(_v) {}

    static t n(uint64_t a0, std::pair<t, t> a1) {
      return t(N{a0, std::make_shared<std::pair<t, t>>(std::move(a1))});
    }

    static t e() { return t(E{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t sz() const {
      const t *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const t *_self;
      };

      struct _after_first_sz {
        uint64_t n;
        const t *b;
      };

      struct _after_second_sz {
        uint64_t n;
        uint64_t sz_a;
      };

      using _frame = std::variant<_call, _after_first_sz, _after_second_sz>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (crane::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          if (crane::holds_alternative<E>(_self->v())) {
            _result = 0;
          } else {
            const auto &[n, p] = crane::get<N>(_self->v());
            const auto &[a, b] = *p;
            _stack.emplace_back(_after_first_sz{n, &b});
            _stack.emplace_back(_call{&a});
          }
        } else if (crane::holds_alternative<_after_first_sz>(_popped)) {
          const t &b = *crane::get<_after_first_sz>(_popped).b;
          auto [n, _] = std::move(crane::get<_after_first_sz>(_popped));
          _stack.pop_back();
          _stack.emplace_back(_after_second_sz{n, _result});
          _stack.emplace_back(_call{&b});
        } else {
          auto [n, sz_a] = std::move(crane::get<_after_second_sz>(_popped));
          _stack.pop_back();
          _result = n + sz_a + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F> P t_rec(F &&n, P e) const {
      return this->template t_rect<P>(n, std::move(e));
    }

    template <typename P, typename F> P t_rect(F &&n, P e) const {
      if (crane::holds_alternative<E>(this->v())) {
        return e;
      }
      const auto &[n0, p] = crane::get<N>(this->v());
      return n(n0, *p);
    }
  };

  static t leaf(uint64_t n);

  struct reader {
    // DATA
    crane::fn<uint64_t(uint64_t)> a0;

    // ACCESSORS
    reader clone() const { return {a0}; }

    // CREATORS
    static reader reader0(crane::fn<uint64_t(uint64_t)> a0) {
      return {std::move(a0)};
    }

    uint64_t read(uint64_t k) const {
      const auto &[f] = *this;
      return f(k);
    }

    template <typename P, typename F> P reader_rec(F &&reader0) const {
      return this->template reader_rect<P>(reader0);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &,
                                     const crane::fn<uint64_t(uint64_t)> &>
    P reader_rect(F &&reader0) const {
      const auto &[n] = *this;
      return reader0(n);
    }
  };

  static reader read_with(t x);
  static inline const uint64_t size =
      read_with(t::n(2, std::make_pair(leaf(3), leaf(4)))).read(0);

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

    List<crane::fn<uint64_t(uint64_t)>> subs() const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
      };

      struct _after_first_subs {
        crane::shared_box<tree> l;
        const tree *r;
      };

      struct _after_second_subs {
        List<crane::fn<uint64_t(uint64_t)>> subs_l_value;
        crane::shared_box<tree> l;
      };

      using _frame = std::variant<_call, _after_first_subs, _after_second_subs>;
      List<crane::fn<uint64_t(uint64_t)>> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (crane::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          if (crane::holds_alternative<Leaf>(_self->v())) {
            _result = List<crane::fn<uint64_t(uint64_t)>>::nil();
          } else {
            const auto &[l, _, r] = crane::get<Node>(_self->v());
            const tree &l_value = *l;
            _stack.emplace_back(_after_first_subs{l, r.get()});
            _stack.emplace_back(_call{&l_value});
          }
        } else if (crane::holds_alternative<_after_first_subs>(_popped)) {
          auto [l, r_ptr] = std::move(crane::get<_after_first_subs>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          const tree &l_value = *l;
          _stack.emplace_back(
              _after_second_subs{std::move(_result), std::move(l)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [subs_l_value, l] =
              std::move(crane::get<_after_second_subs>(_popped));
          _stack.pop_back();
          const tree &l_value = *l;
          _result = List<crane::fn<uint64_t(uint64_t)>>::cons(
              [=, l_value = l_value](uint64_t y) { return y + l_value.sum(); },
              subs_l_value.app(std::move(_result)));
        }
      }
      return _result;
    }

    uint64_t sum() const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
      };

      struct _after_first_sum {
        uint64_t x;
        const tree *r;
      };

      struct _after_second_sum {
        uint64_t x;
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
          if (crane::holds_alternative<Leaf>(_self->v())) {
            _result = 0;
          } else {
            const auto &[l, x, r] = crane::get<Node>(_self->v());
            _stack.emplace_back(_after_first_sum{x, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (crane::holds_alternative<_after_first_sum>(_popped)) {
          auto [x, r_ptr] = std::move(crane::get<_after_first_sum>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(_after_second_sum{x, _result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [x, sum_result] =
              std::move(crane::get<_after_second_sum>(_popped));
          _stack.pop_back();
          _result = sum_result + x + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F> P tree_rec(P leaf0, F &&node) const {
      return this->template tree_rect<P>(std::move(leaf0), node);
    }

    template <typename P, typename F> P tree_rect(P leaf0, F &&node) const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
      };

      struct _after_first_tree_rect {
        crane::shared_box<tree> t2;
        uint64_t n;
        const tree *t3;
      };

      struct _after_second_tree_rect {
        crane::shared_box<tree> t2;
        uint64_t n;
        const tree *t3;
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
          if (crane::holds_alternative<Leaf>(_self->v())) {
            _result = leaf0;
          } else {
            const auto &[t2, n, t3] = crane::get<Node>(_self->v());
            _stack.emplace_back(_after_first_tree_rect{t2, n, t3.get()});
            _stack.emplace_back(_call{t2.get()});
          }
        } else if (crane::holds_alternative<_after_first_tree_rect>(_popped)) {
          auto [t2, n, t3_ptr] =
              std::move(crane::get<_after_first_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t3 = *t3_ptr;
          _stack.emplace_back(_after_second_tree_rect{std::move(t2), n, &t3,
                                                      std::move(_result)});
          _stack.emplace_back(_call{t3_ptr});
        } else {
          const tree &t3 = *crane::get<_after_second_tree_rect>(_popped).t3;
          auto [t2, n, _, tree_rect_result] =
              std::move(crane::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          _result =
              node(*t2, std::move(tree_rect_result), n, t3, std::move(_result));
        }
      }
      return _result;
    }
  };

  static inline const tree t0 = crane::immortal(tree::node(
      tree::node(tree::leaf(), 1, tree::leaf()), 2,
      tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 4, tree::leaf())));
  static inline const uint64_t left_sums =
      t0.subs().template fold_left<uint64_t>(
          [](uint64_t a, const crane::fn<uint64_t(uint64_t)> &f) {
            return a + f(UINT64_C(0));
          },
          UINT64_C(0));
};
