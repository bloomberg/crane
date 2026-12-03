#pragma once
/// @file
/// `Set Crane FastVariant`: every inductive's alternatives in `crane::variant`.
/// Covers a value-type inductive and its matches, a loopified function (whose
/// frames are a variant too), a coinductive (whose lazy cell holds one), and
/// the driver's own matches through the `crane::` accessors.

#include "crane_fn.h"
#include "crane_variant.h"
#include "lazy.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <type_traits>
#include <utility>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = crane::variant<Nil, Cons>;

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
      if (auto *_alt = crane::get_if<Cons>(&_v)) {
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
    requires std::is_invocable_r_v<T1, F &, A &, T1 &&>
  T1 fold_right(F &&f, T1 a0) const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_fold_right {
      A b;
    };

    using _frame = crane::variant<_call, _after_fold_right>;
    T1 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (crane::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(crane::get<_call>(_popped));
        _stack.pop_back();
        if (crane::holds_alternative<Nil>(_self->v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = crane::get<Cons>(_self->v());
          _stack.emplace_back(_after_fold_right{b});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [b] = std::move(crane::get<_after_fold_right>(_popped));
        _stack.pop_back();
        _result = f(b, std::move(_result));
      }
    }
    return _result;
  }
};

struct FastVariant {
  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree> a0;
      uint64_t a1;
      std::shared_ptr<tree> a2;
    };

    using variant_t = crane::variant<Leaf, Node>;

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
      if (crane::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = crane::get_if<Node>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = crane::get_if<Node>(&_v)) {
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

    uint64_t size() const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
      };

      struct _after_first_size {
        const tree *r;
      };

      struct _after_second_size {
        uint64_t size_result;
      };

      using _frame =
          crane::variant<_call, _after_first_size, _after_second_size>;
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
            const auto &[l, _, r] = crane::get<Node>(_self->v());
            _stack.emplace_back(_after_first_size{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (crane::holds_alternative<_after_first_size>(_popped)) {
          auto [r_ptr] = std::move(crane::get<_after_first_size>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(_after_second_size{_result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [size_result] =
              std::move(crane::get<_after_second_size>(_popped));
          _stack.pop_back();
          _result = size_result + _result + 1;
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

      using _frame = crane::variant<_call, _after_first_sum, _after_second_sum>;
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

    tree insert(uint64_t x) const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
      };

      struct _after_insert {
        uint64_t y;
        std::shared_ptr<tree> r;
      };

      struct _after_insert_in_false {
        std::shared_ptr<tree> l;
        uint64_t y;
      };

      using _frame =
          crane::variant<_call, _after_insert, _after_insert_in_false>;
      tree _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (crane::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          if (crane::holds_alternative<Leaf>(_self->v())) {
            _result = tree::node(tree::leaf(), x, tree::leaf());
          } else {
            const auto &[l, y, r] = crane::get<Node>(_self->v());
            if (x <= y) {
              _stack.emplace_back(_after_insert{y, r});
              _stack.emplace_back(_call{l.get()});
            } else {
              _stack.emplace_back(_after_insert_in_false{l, y});
              _stack.emplace_back(_call{r.get()});
            }
          }
        } else if (crane::holds_alternative<_after_insert>(_popped)) {
          auto [y, r] = std::move(crane::get<_after_insert>(_popped));
          _stack.pop_back();
          _result = tree::node(std::move(_result), y, crane::shared_child(r));
        } else {
          auto [l, y] = std::move(crane::get<_after_insert_in_false>(_popped));
          _stack.pop_back();
          _result = tree::node(crane::shared_child(l), y, std::move(_result));
        }
      }
      return _result;
    }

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

      using _frame = crane::variant<_call, _after_first_tree_rect,
                                    _after_second_tree_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (crane::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          if (crane::holds_alternative<Leaf>(_self->v())) {
            _result = leaf;
          } else {
            const auto &[t0, n, t1] = crane::get<Node>(_self->v());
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
          const tree &t1 = *crane::get<_after_second_tree_rect>(_popped).t1;
          auto [t0, n, _, tree_rect_result] =
              std::move(crane::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          _result =
              node(*t0, std::move(tree_rect_result), n, t1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static tree build(const List<uint64_t> &l);

  struct shape {
    // TYPES
    struct Circle {
      uint64_t a0;
    };

    struct Rect {
      uint64_t a0;
      uint64_t a1;
    };

    struct Empty {};

    using variant_t = crane::variant<Circle, Rect, Empty>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    shape() {}

    explicit shape(Circle _v) : v_(std::move(_v)) {}

    explicit shape(Rect _v) : v_(std::move(_v)) {}

    explicit shape(Empty _v) : v_(_v) {}

    static shape circle(uint64_t a0) { return shape(Circle{a0}); }

    static shape rect(uint64_t a0, uint64_t a1) { return shape(Rect{a0, a1}); }

    static shape empty() { return shape(Empty{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t area() const {
      if (crane::holds_alternative<Circle>(this->v())) {
        const auto &[r] = crane::get<Circle>(this->v());
        return 3 * r * r;
      } else if (crane::holds_alternative<Rect>(this->v())) {
        const auto &[w, h] = crane::get<Rect>(this->v());
        return w * h;
      } else {
        return 0;
      }
    }

    template <typename P, typename F, typename G>
    P shape_rec(F &&circle, G &&rect, P empty) const {
      return this->template shape_rect<P>(circle, rect, std::move(empty));
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &, const uint64_t &>
    P shape_rect(F &&circle, G &&rect, P empty) const {
      if (crane::holds_alternative<Circle>(this->v())) {
        const auto &[n] = crane::get<Circle>(this->v());
        return circle(n);
      } else if (crane::holds_alternative<Rect>(this->v())) {
        const auto &[n, n0] = crane::get<Rect>(this->v());
        return rect(n, n0);
      } else {
        return empty;
      }
    }
  };

  struct stream {
    // TYPES
    template <typename S0 = stream> struct Cons_ {
      uint64_t a0;
      S0 a1;
    };

    using Cons = Cons_<>;
    using variant_t = crane::variant<Cons>;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    stream() {}

    explicit stream(Cons _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit stream(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static stream cons(uint64_t a0, stream a1) {
      return stream(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<0>, a0, std::move(a1)));
    }

    explicit stream(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

    template <typename F> static stream lazy_(F &&thunk) {
      return stream(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  static stream from(uint64_t n);
  static List<uint64_t> take(uint64_t n, const stream &s);
  static inline const tree sample =
      build(List<uint64_t>::of({5, 2, 8, 1, 9, 3}));
  static inline const List<shape> shapes =
      List<shape>::of({shape::circle(2), shape::rect(3, 4), shape::empty()});
  static inline const List<uint64_t> first_three = take(3, from(10));
};
