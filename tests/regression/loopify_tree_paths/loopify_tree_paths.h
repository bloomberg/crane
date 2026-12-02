#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations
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

  /// Concatenation of two lists
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(a, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur = l1.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct LoopifyTreePaths {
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

    List<uint64_t> flatten_paths() const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of flatten_paths.
      struct _call {
        const tree *_self;
      };

      struct _after_first_flatten_paths {
        uint64_t x;
        const tree *r;
      };

      struct _after_second_flatten_paths {
        uint64_t x;
        List<uint64_t> flatten_paths_result;
      };

      using _frame = std::variant<_call, _after_first_flatten_paths,
                                  _after_second_flatten_paths>;
      List<uint64_t> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = List<uint64_t>::nil();
          } else {
            const auto &[l, x, r] = std::get<tree::Node>(_sv.v());
            _stack.emplace_back(_after_first_flatten_paths{x, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_flatten_paths>(_popped)) {
          auto [x, r_ptr] =
              std::move(std::get<_after_first_flatten_paths>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(
              _after_second_flatten_paths{x, std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [x, flatten_paths_result] =
              std::move(std::get<_after_second_flatten_paths>(_popped));
          _stack.pop_back();
          _result = List<uint64_t>::cons(
              x, flatten_paths_result.app(std::move(_result)));
        }
      }
      return _result;
    }

    uint64_t max_path_sum() const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of max_path_sum.
      struct _call {
        const tree *_self;
      };

      struct _after_first_max_path_sum {
        uint64_t x;
        const tree *r;
      };

      struct _after_second_max_path_sum {
        uint64_t x;
        uint64_t max_path_sum_result;
      };

      using _frame = std::variant<_call, _after_first_max_path_sum,
                                  _after_second_max_path_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[l, x, r] = std::get<tree::Node>(_sv.v());
            _stack.emplace_back(_after_first_max_path_sum{x, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_max_path_sum>(_popped)) {
          auto [x, r_ptr] =
              std::move(std::get<_after_first_max_path_sum>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(_after_second_max_path_sum{x, _result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [x, max_path_sum_result] =
              std::move(std::get<_after_second_max_path_sum>(_popped));
          _stack.pop_back();
          _result = x + std::max(max_path_sum_result, _result);
        }
      }
      return _result;
    }

    std::optional<List<uint64_t>> find_path_sum(uint64_t acc,
                                                uint64_t target) const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of find_path_sum.
      struct _call {
        const tree *_self;
        uint64_t acc;
      };

      struct _after_first_find_path_sum {
        uint64_t x;
        const tree *r;
        uint64_t new_acc;
      };

      struct _after_second_find_path_sum {
        uint64_t x;
      };

      using _frame = std::variant<_call, _after_first_find_path_sum,
                                  _after_second_find_path_sum>;
      std::optional<List<uint64_t>> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, acc});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, acc] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            if (acc == target) {
              _result =
                  std::make_optional<List<uint64_t>>(List<uint64_t>::nil());
            } else {
              _result = std::optional<List<uint64_t>>();
            }
          } else {
            const auto &[l, x, r] = std::get<tree::Node>(_sv.v());
            uint64_t new_acc = acc + x;
            _stack.emplace_back(_after_first_find_path_sum{x, r.get(),
                                                           new_acc});
            _stack.emplace_back(_call{l.get(), new_acc});
          }
        } else if (std::holds_alternative<_after_first_find_path_sum>(_popped)) {
          auto [x, r_ptr, new_acc] =
              std::move(std::get<_after_first_find_path_sum>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          std::optional<List<uint64_t>> _tmp2 = std::move(_result);
          if (_tmp2.has_value()) {
            const List<uint64_t> &path = *_tmp2;
            _result = std::make_optional<List<uint64_t>>(
                List<uint64_t>::cons(x, path));
          } else {
            _stack.emplace_back(_after_second_find_path_sum{x});
            _stack.emplace_back(_call{r_ptr, new_acc});
          }
        } else {
          auto [x] = std::move(std::get<_after_second_find_path_sum>(_popped));
          _stack.pop_back();
          std::optional<List<uint64_t>> _tmp1 = std::move(_result);
          if (_tmp1.has_value()) {
            const List<uint64_t> &path = *_tmp1;
            _result = std::make_optional<List<uint64_t>>(
                List<uint64_t>::cons(x, path));
          } else {
            _result = std::optional<List<uint64_t>>();
          }
        }
      }
      return _result;
    }

    uint64_t count_paths_sum(uint64_t target) const {
      return this->count_paths_sum_aux(UINT64_C(0), target);
    }

    uint64_t count_paths_sum_aux(uint64_t acc, uint64_t target) const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of count_paths_sum_aux.
      struct _call {
        const tree *_self;
        uint64_t acc;
      };

      struct _after_first_count_paths_sum_aux {
        const tree *r;
        uint64_t new_acc;
      };

      struct _after_second_count_paths_sum_aux {
        uint64_t count_paths_sum_aux_result;
      };

      using _frame = std::variant<_call, _after_first_count_paths_sum_aux,
                                  _after_second_count_paths_sum_aux>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, acc});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, acc] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            if (acc == target) {
              _result = 1;
            } else {
              _result = 0;
            }
          } else {
            const auto &[l, x, r] = std::get<tree::Node>(_sv.v());
            uint64_t new_acc = acc + x;
            _stack.emplace_back(
                _after_first_count_paths_sum_aux{r.get(), new_acc});
            _stack.emplace_back(_call{l.get(), new_acc});
          }
        } else if (std::holds_alternative<_after_first_count_paths_sum_aux>(
                       _popped)) {
          auto [r_ptr, new_acc] =
              std::move(std::get<_after_first_count_paths_sum_aux>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(_after_second_count_paths_sum_aux{_result});
          _stack.emplace_back(_call{r_ptr, new_acc});
        } else {
          auto [count_paths_sum_aux_result] =
              std::move(std::get<_after_second_count_paths_sum_aux>(_popped));
          _stack.pop_back();
          _result = count_paths_sum_aux_result + _result;
        }
      }
      return _result;
    }

    List<List<uint64_t>> paths() const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of paths.
      struct _call {
        const tree *_self;
      };

      struct _after_first_paths {
        uint64_t x;
        const tree *r;
      };

      struct _after_second_paths {
        uint64_t x;
        List<List<uint64_t>> paths_result;
      };

      using _frame =
          std::variant<_call, _after_first_paths, _after_second_paths>;
      List<List<uint64_t>> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = List<List<uint64_t>>::cons(List<uint64_t>::nil(),
                                                 List<List<uint64_t>>::nil());
          } else {
            const auto &[l, x, r] = std::get<tree::Node>(_sv.v());
            _stack.emplace_back(_after_first_paths{x, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_paths>(_popped)) {
          auto [x, r_ptr] = std::move(std::get<_after_first_paths>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(_after_second_paths{x, std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [x, paths_result] =
              std::move(std::get<_after_second_paths>(_popped));
          _stack.pop_back();
          _result = map_cons(x, paths_result).app(map_cons(x, _result));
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
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[t0, n, t1] = std::get<tree::Node>(_sv.v());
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
          auto [t0, n, t1_ptr, tree_rect_result] =
              std::move(std::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t1 = *t1_ptr;
          _result =
              f0(*t0, std::move(tree_rect_result), n, t1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static List<List<uint64_t>> map_cons(uint64_t x,
                                       const List<List<uint64_t>> &ll);

  struct bool_tree {
    // TYPES
    struct BLeaf {
      uint64_t a0;
    };

    struct BNode {
      std::shared_ptr<bool_tree> a0;
      std::shared_ptr<bool_tree> a1;
    };

    using variant_t = std::variant<BLeaf, BNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    bool_tree() {}

    explicit bool_tree(BLeaf _v) : v_(std::move(_v)) {}

    explicit bool_tree(BNode _v) : v_(std::move(_v)) {}

    static bool_tree bleaf(uint64_t a0) { return bool_tree(BLeaf{a0}); }

    static bool_tree bnode(crane::shared_child_slot<bool_tree> a0,
                           crane::shared_child_slot<bool_tree> a1) {
      return bool_tree(BNode{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~bool_tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<BLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<BNode>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<bool_tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<BNode>(&_v)) {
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

    bool_tree(const bool_tree &) = default;
    bool_tree &operator=(const bool_tree &) = default;
    bool_tree(bool_tree &&) = default;
    bool_tree &operator=(bool_tree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename F0>
      requires std::is_invocable_r_v<bool, F0 &, const uint64_t &>
    bool and_search(F0 &&p) const {
      const bool_tree *_self = this;

      // Explicit stack for the non-tail recursion of and_search.
      struct _call {
        const bool_tree *_self;
      };

      struct _after_first_and_search {
        const bool_tree *r;
      };

      struct _after_second_and_search {
        bool and_search_result;
      };

      using _frame = std::variant<_call, _after_first_and_search,
                                  _after_second_and_search>;
      bool _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<bool_tree::BLeaf>(_sv.v())) {
            const auto &[x] = std::get<bool_tree::BLeaf>(_sv.v());
            _result = p(x);
          } else {
            const auto &[l, r] = std::get<bool_tree::BNode>(_sv.v());
            _stack.emplace_back(_after_first_and_search{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_and_search>(_popped)) {
          auto [r_ptr] = std::move(std::get<_after_first_and_search>(_popped));
          _stack.pop_back();
          const bool_tree &r = *r_ptr;
          _stack.emplace_back(_after_second_and_search{_result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [and_search_result] =
              std::move(std::get<_after_second_and_search>(_popped));
          _stack.pop_back();
          _result = and_search_result && _result;
        }
      }
      return _result;
    }

    template <typename F0>
      requires std::is_invocable_r_v<bool, F0 &, const uint64_t &>
    bool or_search(F0 &&p) const {
      const bool_tree *_self = this;

      // Explicit stack for the non-tail recursion of or_search.
      struct _call {
        const bool_tree *_self;
      };

      struct _after_first_or_search {
        const bool_tree *r;
      };

      struct _after_second_or_search {
        bool or_search_result;
      };

      using _frame =
          std::variant<_call, _after_first_or_search, _after_second_or_search>;
      bool _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<bool_tree::BLeaf>(_sv.v())) {
            const auto &[x] = std::get<bool_tree::BLeaf>(_sv.v());
            _result = p(x);
          } else {
            const auto &[l, r] = std::get<bool_tree::BNode>(_sv.v());
            _stack.emplace_back(_after_first_or_search{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_or_search>(_popped)) {
          auto [r_ptr] = std::move(std::get<_after_first_or_search>(_popped));
          _stack.pop_back();
          const bool_tree &r = *r_ptr;
          _stack.emplace_back(_after_second_or_search{_result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [or_search_result] =
              std::move(std::get<_after_second_or_search>(_popped));
          _stack.pop_back();
          _result = or_search_result || _result;
        }
      }
      return _result;
    }

    template <typename P, typename F0, typename F1>
    P bool_tree_rec(F0 &&f, F1 &&f0) const {
      return this->template bool_tree_rect<P>(f, f0);
    }

    template <typename P, typename F0, typename F1>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P bool_tree_rect(F0 &&f, F1 &&f0) const {
      const bool_tree *_self = this;

      // Explicit stack for the non-tail recursion of bool_tree_rect.
      struct _call {
        const bool_tree *_self;
      };

      struct _after_first_bool_tree_rect {
        std::shared_ptr<bool_tree> b0;
        const bool_tree *b1;
      };

      struct _after_second_bool_tree_rect {
        std::shared_ptr<bool_tree> b0;
        const bool_tree *b1;
        P bool_tree_rect_result;
      };

      using _frame = std::variant<_call, _after_first_bool_tree_rect,
                                  _after_second_bool_tree_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<bool_tree::BLeaf>(_sv.v())) {
            const auto &[n] = std::get<bool_tree::BLeaf>(_sv.v());
            _result = f(n);
          } else {
            const auto &[b0, b1] = std::get<bool_tree::BNode>(_sv.v());
            _stack.emplace_back(_after_first_bool_tree_rect{b0, b1.get()});
            _stack.emplace_back(_call{b0.get()});
          }
        } else if (std::holds_alternative<_after_first_bool_tree_rect>(_popped)) {
          auto [b0, b1_ptr] =
              std::move(std::get<_after_first_bool_tree_rect>(_popped));
          _stack.pop_back();
          const bool_tree &b1 = *b1_ptr;
          _stack.emplace_back(_after_second_bool_tree_rect{std::move(b0), &b1,
                                                           std::move(_result)});
          _stack.emplace_back(_call{b1_ptr});
        } else {
          auto [b0, b1_ptr, bool_tree_rect_result] =
              std::move(std::get<_after_second_bool_tree_rect>(_popped));
          _stack.pop_back();
          const bool_tree &b1 = *b1_ptr;
          _result =
              f0(*b0, std::move(bool_tree_rect_result), b1, std::move(_result));
        }
      }
      return _result;
    }
  };
};
