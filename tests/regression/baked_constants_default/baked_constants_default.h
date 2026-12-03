#pragma once
/// @file
/// `Crane Bake` under the default representation (no SharedVariant): an
/// inductive whose children are `std::shared_ptr`s, a mapped sequence of
/// sequences (static blocks), records holding a mapped string and an option.
/// `baked_constants` covers the refusals and the shared DAG.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <shared_array.h>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>

#include "crane_bake.h"
extern const crane::bake::image crane_baked_table_6bda686fed62;
extern const crane::bake::image crane_baked_big_6a150784210f;
extern const crane::bake::image crane_baked_entries_9913efaaf321;

template <typename A> struct List;

struct ListDef {
  /// `seq` computes the sequence of @p len contiguous integers that starts at
  /// @p start. For instance, `seq 2 3` is `2::3::4::nil`.
  static List<uint64_t> seq(uint64_t start, uint64_t len);
};

struct String0 {
  static std::string append(const std::string &s1, std::string s2);
};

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

    using _frame = std::variant<_call, _after_fold_right>;
    T1 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_fold_right{b});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [b] = std::move(std::get<_after_fold_right>(_popped));
        _stack.pop_back();
        _result = f(b, std::move(_result));
      }
    }
    return _result;
  }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &>
  List<T1> map(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      auto _cell = typename List<T1>::Cons(f(a), nullptr);
      List<T1> &_node =
          _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
      cur = l0.get();
    }
    auto _value = List<T1>::nil();
    (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct BakedConstantsDefault {
  template <typename A, typename P, typename F>
  static P vec_rect(P vnil, F &&vcons, const crane::shared_array<A> &v) {
    if (v.empty()) {
      return vnil;
    }
    const A &a = v.front();
    crane::shared_array<A> v0 = v.drop(1);
    return vcons(a, v0, vec_rect<A, P>(std::move(vnil), vcons, v0));
  }

  template <typename A, typename P, typename F>
  static P vec_rec(P vnil, F &&vcons, const crane::shared_array<A> &v) {
    return vec_rect<A, P>(std::move(vnil), vcons, v);
  }

  template <typename A>
  static crane::shared_array<A> vec_of_list(const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return crane::shared_array<A>{};
    }
    const auto &[x, xs] = std::get<typename List<A>::Cons>(l.v());
    return vec_of_list<A>(*xs).push_front(x);
  }

  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree> l;
      uint64_t x;
      std::shared_ptr<tree> r;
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

    static tree node(crane::shared_child_slot<tree> l, uint64_t x,
                     crane::shared_child_slot<tree> r) {
      return tree(Node{l.take(), x, r.take()});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->l && _alt->l.use_count() == 1) ||
              (_alt->r && _alt->r.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            _stack.push_back(std::move(_alt->l));
          }
          if (_alt->r && _alt->r.use_count() == 1) {
            _stack.push_back(std::move(_alt->r));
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
  };

  template <typename P, typename F>
  static P tree_rect(P leaf, F &&node, const tree &t) {
    if (std::holds_alternative<tree::Leaf>(t.v())) {
      return leaf;
    }
    const auto &[l, x, r] = std::get<tree::Node>(t.v());
    return node(*l, tree_rect<P>(leaf, node, *l), x, *r,
                tree_rect<P>(leaf, node, *r));
  }

  template <typename P, typename F>
  static P tree_rec(P leaf, F &&node, const tree &t) {
    return tree_rect<P>(std::move(leaf), node, t);
  }

  /// `build n` has `2^n - 1` nodes, but only @p n distinct ones: each node's
  /// two children are one value.
  static tree build(uint64_t n);
  static uint64_t size(const tree &t);
  static uint64_t sum_tree(const tree &t);
  /// Baked: a tree of 65535 nodes.
  [[gnu::used]] static inline const tree big =
      crane::bake::read<tree>(crane_baked_big_6a150784210f);
  /// Baked: a table of rows, two of them the same row.
  static crane::shared_array<uint64_t> row(uint64_t k);
  [[gnu::used]] static inline const std::pair<
      crane::shared_array<crane::shared_array<uint64_t>>,
      crane::shared_array<bool>> table = crane::bake::read<
      std::pair<crane::shared_array<crane::shared_array<uint64_t>>,
                crane::shared_array<bool>>>(crane_baked_table_6bda686fed62);

  /// Baked: a list of labelled records holding strings and options.
  struct entry {
    std::string name;
    std::optional<uint64_t> weight;
    tree label;
  };

  [[gnu::used]] static inline const List<entry> entries =
      crane::bake::read<List<entry>>(crane_baked_entries_9913efaaf321);
  static uint64_t big_size();
  static uint64_t big_sum();
  static uint64_t cell(uint64_t i, uint64_t j);
  static bool accept(uint64_t i);
  static std::string names();
  static uint64_t weights();
};
