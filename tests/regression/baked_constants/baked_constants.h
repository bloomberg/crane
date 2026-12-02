#pragma once
/// @file
/// `Crane Bake`: closed constants computed when the command runs and extracted
/// as data, under `Set Crane SharedVariant`: a DAG whose shared subterms stay
/// shared, a mapped random-access sequence of sequences (static blocks), a
/// mapped string and option, and the constants that cannot be baked.

#include "crane_variant.h"
#include "lazy.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <cstdint>
#include <memory>
#include <optional>
#include <shared_array.h>
#include <string>
#include <type_traits>
#include <utility>

#include "crane_bake.h"
extern const crane::bake::image crane_baked_table_c8c1801e8579;
extern const crane::bake::image crane_baked_big_43cf8fb6d90e;
extern const crane::bake::image crane_baked_entries_a4d00e69f151;

template <typename A> struct List;

struct ListDef {
  /// seq computes the sequence of @p len contiguous integers that starts at
  /// @p start. For instance, `seq 2 3` is `2::3::4::nil`.
  static List<uint64_t> seq(uint64_t start, uint64_t len);
};

struct String0 {
  static std::string append(const std::string &s1, std::string s2);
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
    requires std::is_invocable_r_v<T1, F0 &, A &, T1 &&>
  T1 fold_right(F0 &&f, T1 a0) const {
    const List<A> *_self = this;

    // Explicit stack for the non-tail recursion of fold_right.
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
      if (crane::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(crane::get<_call>(_popped));
        _stack.pop_back();
        auto &&_sv = *_self;
        if (crane::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = crane::get<typename List<A>::Cons>(_sv.v());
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const A &>
  List<T1> map(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    crane::shared_box<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (crane::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<T1>::nil();
        (_write ? *(*_write =
                        crane::shared_box<List<T1>>::make(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l0] = crane::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<T1>::Cons(f(a), nullptr);
        List<T1> &_node =
            _write ? *(*_write =
                           crane::shared_box<List<T1>>::make(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &crane::get<typename List<T1>::Cons>(_node.v_mut()).l;
        cur = l0.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct BakedConstants {
  template <typename A, typename P, typename F1>
  static P vec_rect(P f, F1 &&f0, const crane::shared_array<A> &v) {
    if (v.empty()) {
      return f;
    }
    const A &a = v.front();
    crane::shared_array<A> v0 = v.drop(1);
    return f0(a, v0, vec_rect<A, P>(std::move(f), f0, v0));
  }

  template <typename A, typename P, typename F1>
  static P vec_rec(P f, F1 &&f0, const crane::shared_array<A> &v) {
    return vec_rect<A, P>(std::move(f), f0, v);
  }

  template <typename A>
  static crane::shared_array<A> vec_of_list(const List<A> &l) {
    if (crane::holds_alternative<typename List<A>::Nil>(l.v())) {
      return crane::shared_array<A>{};
    } else {
      const auto &[x, xs] = crane::get<typename List<A>::Cons>(l.v());
      return vec_of_list<A>(*xs).push_front(x);
    }
  }

  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      crane::shared_box<tree> l;
      uint64_t x;
      crane::shared_box<tree> r;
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

    static tree node(tree l, uint64_t x, tree r) {
      return tree(Node{crane::shared_box<tree>::make(std::move(l)), x,
                       crane::shared_box<tree>::make(std::move(r))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F1>
  static P tree_rect(P f, F1 &&f0, const tree &t) {
    if (crane::holds_alternative<tree::Leaf>(t.v())) {
      return f;
    } else {
      const auto &[l, x, r] = crane::get<tree::Node>(t.v());
      return f0(*l, tree_rect<P>(f, f0, *l), x, *r, tree_rect<P>(f, f0, *r));
    }
  }

  template <typename P, typename F1>
  static P tree_rec(P f, F1 &&f0, const tree &t) {
    return tree_rect<P>(std::move(f), f0, t);
  }

  /// `build n` has `2^n - 1` nodes, but only @p n distinct ones: each node's
  /// two children are one value.
  static tree build(uint64_t n);
  static uint64_t size(const tree &t);
  static uint64_t sum_tree(const tree &t);
  /// Baked: a DAG of 16 nodes standing for 65535.
  [[gnu::used]] static inline const tree big =
      crane::immortal(crane::bake::read<tree>(crane_baked_big_43cf8fb6d90e));
  /// Baked: a table of rows, two of them the same row.
  static crane::shared_array<uint64_t> row(uint64_t k);
  [[gnu::used]] static inline const std::pair<
      crane::shared_array<crane::shared_array<uint64_t>>,
      crane::shared_array<bool>> table =
      crane::immortal(crane::bake::read<
          std::pair<crane::shared_array<crane::shared_array<uint64_t>>,
                    crane::shared_array<bool>>>(crane_baked_table_c8c1801e8579));

  /// Baked: a list of labelled records holding strings and options.
  struct entry {
    std::string name;
    std::optional<uint64_t> weight;
    tree label;
  };

  [[gnu::used]] static inline const List<entry> entries = crane::immortal(
      crane::bake::read<List<entry>>(crane_baked_entries_a4d00e69f151));
  static uint64_t big_size();
  static uint64_t big_sum();
  static uint64_t cell(uint64_t i, uint64_t j);
  static bool accept(uint64_t i);
  static std::string names();
  static uint64_t weights();
  /// What cannot be baked.
  static uint64_t twice(uint64_t n);
  using a_type = uint64_t;

  struct with_fn {
    crane::fn<uint64_t(uint64_t)> fn;
  };

  static inline const with_fn boxed_fn = crane::immortal(with_fn{twice});

  struct stream {
    // TYPES
    template <typename CraneS0 = stream> struct Cons_ {
      uint64_t hd;
      CraneS0 tl;
    };

    using Cons = Cons_<>;
    using variant_t = std::variant<Cons>;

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

    static stream cons(uint64_t hd, stream tl) {
      return stream(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<0>, hd, std::move(tl)));
    }

    explicit stream(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

    template <typename F> static stream lazy_(F &&thunk) {
      return stream(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  static stream ones();
};
