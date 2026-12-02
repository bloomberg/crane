#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <numeric>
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

/// Consolidated UNIQUE tree algorithms - domain-specific tree operations.
struct LoopifyTrees {
  template <typename A> struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree<A>> l;
      A x;
      std::shared_ptr<tree<A>> r;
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

    static tree<A> leaf() { return tree<A>(Leaf{}); }

    static tree<A> node(crane::shared_child_slot<tree<A>> l, A x,
                        crane::shared_child_slot<tree<A>> r) {
      return tree<A>(Node{l.take(), std::move(x), r.take()});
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
      crane::small_vector<std::shared_ptr<tree<A>>> _stack = {};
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

    /// `tree_map f t` applies f to all values in tree.
    ///
    /// @tparam F0 callable for parameter @p f
    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, A &>
    tree<T1> tree_map(F0 &&f) const {
      const tree<A> *_self = this;

      // Explicit stack for the non-tail recursion of tree_map.
      struct _call {
        const tree<A> *_self;
      };

      struct _after_first_tree_map {
        A x;
        const tree<A> *r;
      };

      struct _after_second_tree_map {
        A x;
        tree<T1> tree_map_result;
      };

      using _frame =
          std::variant<_call, _after_first_tree_map, _after_second_tree_map>;
      tree<T1> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<typename tree<A>::Leaf>(_sv.v())) {
            _result = tree<T1>::leaf();
          } else {
            const auto &[l, x, r] = std::get<typename tree<A>::Node>(_sv.v());
            _stack.emplace_back(_after_first_tree_map{x, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_map>(_popped)) {
          auto [x, r_ptr] = std::move(std::get<_after_first_tree_map>(_popped));
          _stack.pop_back();
          const tree<A> &r = *r_ptr;
          _stack.emplace_back(
              _after_second_tree_map{std::move(x), std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [x, tree_map_result] =
              std::move(std::get<_after_second_tree_map>(_popped));
          _stack.pop_back();
          _result = tree<T1>::node(std::move(tree_map_result), f(x),
                                   std::move(_result));
        }
      }
      return _result;
    }

    /// `mirror_equal t1 t2` checks if t1 and t2 are mirror images.
    bool mirror_equal(const tree<A> &t2) const {
      const tree<A> *_self = this;

      // Explicit stack for the non-tail recursion of mirror_equal.
      struct _call {
        const tree<A> *_self;
        const tree<A> *t2;
      };

      struct _after_first_mirror_equal {
        const tree<A> *r1;
        const tree<A> *l2;
      };

      struct _after_second_mirror_equal {
        bool mirror_equal_result;
      };

      using _frame = std::variant<_call, _after_first_mirror_equal,
                                  _after_second_mirror_equal>;
      bool _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, &t2});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, t2_ptr] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const tree<A> &t2 = *t2_ptr;
          auto &&_sv = *_self;
          if (std::holds_alternative<typename tree<A>::Leaf>(_sv.v())) {
            if (std::holds_alternative<typename tree<A>::Leaf>(t2.v())) {
              _result = true;
            } else {
              _result = false;
            }
          } else {
            const auto &[l1, _, r1] = std::get<typename tree<A>::Node>(_sv.v());
            if (std::holds_alternative<typename tree<A>::Leaf>(t2.v())) {
              _result = false;
            } else {
              const auto &[l2, _, r2] =
                  std::get<typename tree<A>::Node>(t2.v());
              _stack.emplace_back(_after_first_mirror_equal{r1.get(),
                                                            l2.get()});
              _stack.emplace_back(_call{l1.get(), r2.get()});
            }
          }
        } else if (std::holds_alternative<_after_first_mirror_equal>(_popped)) {
          auto [r1_ptr, l2_ptr] =
              std::move(std::get<_after_first_mirror_equal>(_popped));
          _stack.pop_back();
          const tree<A> &r1 = *r1_ptr;
          const tree<A> &l2 = *l2_ptr;
          _stack.emplace_back(_after_second_mirror_equal{_result});
          _stack.emplace_back(_call{r1_ptr, &l2});
        } else {
          auto [mirror_equal_result] =
              std::move(std::get<_after_second_mirror_equal>(_popped));
          _stack.pop_back();
          _result = mirror_equal_result && _result && true;
        }
      }
      return _result;
    }

    /// LoopifyTrees::tree_to_list inorder traversal.
    List<A> tree_to_list() const {
      const tree<A> *_self = this;

      // Explicit stack for the non-tail recursion of tree_to_list.
      struct _call {
        const tree<A> *_self;
      };

      struct _after_first_tree_to_list {
        A x;
        const tree<A> *r;
      };

      struct _after_second_tree_to_list {
        A x;
        List<A> tree_to_list_result;
      };

      using _frame = std::variant<_call, _after_first_tree_to_list,
                                  _after_second_tree_to_list>;
      List<A> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<typename tree<A>::Leaf>(_sv.v())) {
            _result = List<A>::nil();
          } else {
            const auto &[l, x, r] = std::get<typename tree<A>::Node>(_sv.v());
            _stack.emplace_back(_after_first_tree_to_list{x, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_to_list>(_popped)) {
          auto [x, r_ptr] =
              std::move(std::get<_after_first_tree_to_list>(_popped));
          _stack.pop_back();
          const tree<A> &r = *r_ptr;
          _stack.emplace_back(
              _after_second_tree_to_list{std::move(x), std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [x, tree_to_list_result] =
              std::move(std::get<_after_second_tree_to_list>(_popped));
          _stack.pop_back();
          _result = tree_to_list_result.app(
              List<A>::cons(std::move(x), std::move(_result)));
        }
      }
      return _result;
    }

    /// LoopifyTrees::count_leaves counts leaf nodes.
    uint64_t count_leaves() const {
      const tree<A> *_self = this;

      // Explicit stack for the non-tail recursion of count_leaves.
      struct _call {
        const tree<A> *_self;
      };

      struct _after_first_count_leaves {
        const tree<A> *r;
      };

      struct _after_second_count_leaves {
        uint64_t count_leaves_result;
      };

      using _frame = std::variant<_call, _after_first_count_leaves,
                                  _after_second_count_leaves>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<typename tree<A>::Leaf>(_sv.v())) {
            _result = 1;
          } else {
            const auto &[l, _, r] = std::get<typename tree<A>::Node>(_sv.v());
            _stack.emplace_back(_after_first_count_leaves{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_count_leaves>(_popped)) {
          auto [r_ptr] =
              std::move(std::get<_after_first_count_leaves>(_popped));
          _stack.pop_back();
          const tree<A> &r = *r_ptr;
          _stack.emplace_back(_after_second_count_leaves{_result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [count_leaves_result] =
              std::move(std::get<_after_second_count_leaves>(_popped));
          _stack.pop_back();
          _result = count_leaves_result + _result;
        }
      }
      return _result;
    }

    A rightmost(A default_) const {
      // Tail recursion as a loop.
      const tree<A> *cur = this;
      while (true) {
        auto &&_sv = *cur;
        if (std::holds_alternative<typename tree<A>::Leaf>(_sv.v())) {
          return default_;
        } else {
          const auto &[_, x, r] = std::get<typename tree<A>::Node>(_sv.v());
          auto &&_sv = *r;
          if (std::holds_alternative<typename tree<A>::Leaf>(_sv.v())) {
            return x;
          } else {
            cur = r.get();
          }
        }
      }
    }

    /// `leftmost/rightmost` finds edge values.
    A leftmost(A default_) const {
      // Tail recursion as a loop.
      const tree<A> *cur = this;
      while (true) {
        auto &&_sv = *cur;
        if (std::holds_alternative<typename tree<A>::Leaf>(_sv.v())) {
          return default_;
        } else {
          const auto &[l, x, _] = std::get<typename tree<A>::Node>(_sv.v());
          auto &&_sv = *l;
          if (std::holds_alternative<typename tree<A>::Leaf>(_sv.v())) {
            return x;
          } else {
            cur = l.get();
          }
        }
      }
    }

    /// LoopifyTrees::same_shape tests structural equality.
    template <typename T1> bool same_shape(const tree<T1> &t2) const {
      const tree<A> *_self = this;

      // Explicit stack for the non-tail recursion of same_shape.
      struct _call {
        const tree<A> *_self;
        const tree<T1> *t2;
      };

      struct _after_first_same_shape {
        const tree<A> *r1;
        const tree<T1> *r2;
      };

      using _frame = std::variant<_call, _after_first_same_shape>;
      bool _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, &t2});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, t2_ptr] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const tree<T1> &t2 = *t2_ptr;
          auto &&_sv = *_self;
          if (std::holds_alternative<typename tree<A>::Leaf>(_sv.v())) {
            if (std::holds_alternative<typename tree<T1>::Leaf>(t2.v())) {
              _result = true;
            } else {
              _result = false;
            }
          } else {
            const auto &[l1, _, r1] = std::get<typename tree<A>::Node>(_sv.v());
            if (std::holds_alternative<typename tree<T1>::Leaf>(t2.v())) {
              _result = false;
            } else {
              const auto &[l2, _, r2] =
                  std::get<typename tree<T1>::Node>(t2.v());
              _stack.emplace_back(_after_first_same_shape{r1.get(), r2.get()});
              _stack.emplace_back(_call{l1.get(), l2.get()});
            }
          }
        } else {
          auto [r1_ptr, r2_ptr] =
              std::move(std::get<_after_first_same_shape>(_popped));
          _stack.pop_back();
          const tree<A> &r1 = *r1_ptr;
          const tree<T1> &r2 = *r2_ptr;
          if (_result) {
            _stack.emplace_back(_call{r1_ptr, &r2});
          } else {
            _result = false;
          }
        }
      }
      return _result;
    }

    tree<A> mirror() const {
      const tree<A> *_self = this;

      // Explicit stack for the non-tail recursion of mirror.
      struct _call {
        const tree<A> *_self;
      };

      struct _after_first_mirror {
        const tree<A> *l;
        A x;
      };

      struct _after_second_mirror {
        A x;
        tree<A> mirror_result;
      };

      using _frame =
          std::variant<_call, _after_first_mirror, _after_second_mirror>;
      tree<A> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<typename tree<A>::Leaf>(_sv.v())) {
            _result = tree<A>::leaf();
          } else {
            const auto &[l, x, r] = std::get<typename tree<A>::Node>(_sv.v());
            _stack.emplace_back(_after_first_mirror{l.get(), x});
            _stack.emplace_back(_call{r.get()});
          }
        } else if (std::holds_alternative<_after_first_mirror>(_popped)) {
          auto [l_ptr, x] = std::move(std::get<_after_first_mirror>(_popped));
          _stack.pop_back();
          const tree<A> &l = *l_ptr;
          _stack.emplace_back(
              _after_second_mirror{std::move(x), std::move(_result)});
          _stack.emplace_back(_call{l_ptr});
        } else {
          auto [x, mirror_result] =
              std::move(std::get<_after_second_mirror>(_popped));
          _stack.pop_back();
          _result = tree<A>::node(std::move(mirror_result), std::move(x),
                                  std::move(_result));
        }
      }
      return _result;
    }

    uint64_t tree_size() const {
      const tree<A> *_self = this;

      // Explicit stack for the non-tail recursion of tree_size.
      struct _call {
        const tree<A> *_self;
      };

      struct _after_first_tree_size {
        const tree<A> *r;
      };

      struct _after_second_tree_size {
        uint64_t tree_size_result;
      };

      using _frame =
          std::variant<_call, _after_first_tree_size, _after_second_tree_size>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<typename tree<A>::Leaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[l, _, r] = std::get<typename tree<A>::Node>(_sv.v());
            _stack.emplace_back(_after_first_tree_size{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_size>(_popped)) {
          auto [r_ptr] = std::move(std::get<_after_first_tree_size>(_popped));
          _stack.pop_back();
          const tree<A> &r = *r_ptr;
          _stack.emplace_back(_after_second_tree_size{_result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [tree_size_result] =
              std::move(std::get<_after_second_tree_size>(_popped));
          _stack.pop_back();
          _result = tree_size_result + _result + 1;
        }
      }
      return _result;
    }

    uint64_t tree_height() const {
      const tree<A> *_self = this;

      // Explicit stack for the non-tail recursion of tree_height.
      struct _call {
        const tree<A> *_self;
      };

      struct _after_first_tree_height {
        const tree<A> *r;
      };

      struct _after_second_tree_height {
        uint64_t tree_height_result;
      };

      using _frame = std::variant<_call, _after_first_tree_height,
                                  _after_second_tree_height>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<typename tree<A>::Leaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[l, _, r] = std::get<typename tree<A>::Node>(_sv.v());
            _stack.emplace_back(_after_first_tree_height{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_height>(_popped)) {
          auto [r_ptr] = std::move(std::get<_after_first_tree_height>(_popped));
          _stack.pop_back();
          const tree<A> &r = *r_ptr;
          uint64_t lh = _result;
          _stack.emplace_back(_after_second_tree_height{lh});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [lh] = std::move(std::get<_after_second_tree_height>(_popped));
          _stack.pop_back();
          _result = (lh <= _result ? _result : lh) + 1;
        }
      }
      return _result;
    }

    template <typename T1, typename F1> T1 tree_rec(T1 f, F1 &&f0) const {
      return this->template tree_rect<T1>(std::move(f), f0);
    }

    template <typename T1, typename F1> T1 tree_rect(T1 f, F1 &&f0) const {
      const tree<A> *_self = this;

      // Explicit stack for the non-tail recursion of tree_rect.
      struct _call {
        const tree<A> *_self;
      };

      struct _after_first_tree_rect {
        std::shared_ptr<tree<A>> t0;
        A y;
        const tree<A> *t1;
      };

      struct _after_second_tree_rect {
        std::shared_ptr<tree<A>> t0;
        A y;
        const tree<A> *t1;
        T1 tree_rect_result;
      };

      using _frame =
          std::variant<_call, _after_first_tree_rect, _after_second_tree_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<typename tree<A>::Leaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[t0, y, t1] = std::get<typename tree<A>::Node>(_sv.v());
            _stack.emplace_back(_after_first_tree_rect{t0, y, t1.get()});
            _stack.emplace_back(_call{t0.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
          auto [t0, y, t1_ptr] =
              std::move(std::get<_after_first_tree_rect>(_popped));
          _stack.pop_back();
          const tree<A> &t1 = *t1_ptr;
          _stack.emplace_back(_after_second_tree_rect{
              std::move(t0), std::move(y), &t1, std::move(_result)});
          _stack.emplace_back(_call{t1_ptr});
        } else {
          auto [t0, y, t1_ptr, tree_rect_result] =
              std::move(std::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          const tree<A> &t1 = *t1_ptr;
          _result =
              f0(*t0, std::move(tree_rect_result), y, t1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static uint64_t tree_sum(const tree<uint64_t> &t);
  /// LoopifyTrees::leaf_sum sums only leaf values.
  static uint64_t leaf_sum(const tree<uint64_t> &t);
  /// LoopifyTrees::insert_bst BST insertion.
  static tree<uint64_t> insert_bst(uint64_t x, const tree<uint64_t> &t);
  /// `count_paths t n` counts root-to-leaf paths that sum to n.
  static uint64_t count_paths(const tree<uint64_t> &t, uint64_t n);
  /// LoopifyTrees::sum_of_max_branches sums maximum values along each path.
  static uint64_t sum_of_max_branches(const tree<uint64_t> &t);

  struct ternary {
    // TYPES
    struct TLeaf {};

    struct TNode {
      std::shared_ptr<ternary> a0;
      std::shared_ptr<ternary> a1;
      std::shared_ptr<ternary> a2;
      uint64_t a3;
    };

    using variant_t = std::variant<TLeaf, TNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ternary() {}

    explicit ternary(TLeaf _v) : v_(_v) {}

    explicit ternary(TNode _v) : v_(std::move(_v)) {}

    static ternary tleaf() { return ternary(TLeaf{}); }

    static ternary tnode(crane::shared_child_slot<ternary> a0,
                         crane::shared_child_slot<ternary> a1,
                         crane::shared_child_slot<ternary> a2, uint64_t a3) {
      return ternary(TNode{a0.take(), a1.take(), a2.take(), a3});
    }

    // MANIPULATORS
    ~ternary() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<TLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<TNode>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<ternary>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<TNode>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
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

    ternary(const ternary &) = default;
    ternary &operator=(const ternary &) = default;
    ternary(ternary &&) = default;
    ternary &operator=(ternary &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t ternary_depth() const {
      const ternary *_self = this;

      // Explicit stack for the non-tail recursion of ternary_depth.
      struct _call {
        const ternary *_self;
      };

      struct _after_first_ternary_depth {
        const ternary *t2;
        const ternary *t3;
      };

      struct _after_second_ternary_depth {
        const ternary *t3;
        uint64_t ternary_depth_result;
      };

      struct _after_third_ternary_depth {
        uint64_t ternary_depth_result_0;
        uint64_t ternary_depth_result_1;
      };

      using _frame =
          std::variant<_call, _after_first_ternary_depth,
                       _after_second_ternary_depth, _after_third_ternary_depth>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<ternary::TLeaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[t1, t2, t3, _] = std::get<ternary::TNode>(_sv.v());
            _stack.emplace_back(_after_first_ternary_depth{t2.get(), t3.get()});
            _stack.emplace_back(_call{t1.get()});
          }
        } else if (std::holds_alternative<_after_first_ternary_depth>(_popped)) {
          auto [t2_ptr, t3_ptr] =
              std::move(std::get<_after_first_ternary_depth>(_popped));
          _stack.pop_back();
          const ternary &t2 = *t2_ptr;
          const ternary &t3 = *t3_ptr;
          uint64_t d1 = _result;
          _stack.emplace_back(_after_second_ternary_depth{&t3, d1});
          _stack.emplace_back(_call{t2_ptr});
        } else if (std::holds_alternative<_after_second_ternary_depth>(_popped)) {
          auto [t3_ptr, d1] =
              std::move(std::get<_after_second_ternary_depth>(_popped));
          _stack.pop_back();
          const ternary &t3 = *t3_ptr;
          uint64_t d2 = _result;
          _stack.emplace_back(_after_third_ternary_depth{d1, d2});
          _stack.emplace_back(_call{t3_ptr});
        } else {
          auto [d1, d2] =
              std::move(std::get<_after_third_ternary_depth>(_popped));
          _stack.pop_back();
          _result = [&]() -> uint64_t {
            if ((d1 <= d2 ? d2 : d1) <= _result) {
              return _result;
            }
            if (d1 <= d2) {
              return d2;
            }
            return d1;
          }() + 1;
        }
      }
      return _result;
    }

    uint64_t ternary_sum() const {
      const ternary *_self = this;

      // Explicit stack for the non-tail recursion of ternary_sum.
      struct _call {
        const ternary *_self;
      };

      struct _after_first_ternary_sum {
        const ternary *t2;
        const ternary *t3;
        uint64_t x;
      };

      struct _after_second_ternary_sum {
        const ternary *t3;
        uint64_t x;
        uint64_t ternary_sum_result;
      };

      struct _after_third_ternary_sum {
        uint64_t x;
        uint64_t ternary_sum_result_0;
        uint64_t ternary_sum_result_1;
      };

      using _frame =
          std::variant<_call, _after_first_ternary_sum,
                       _after_second_ternary_sum, _after_third_ternary_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<ternary::TLeaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[t1, t2, t3, x] = std::get<ternary::TNode>(_sv.v());
            _stack.emplace_back(_after_first_ternary_sum{t2.get(), t3.get(),
                                                         x});
            _stack.emplace_back(_call{t1.get()});
          }
        } else if (std::holds_alternative<_after_first_ternary_sum>(_popped)) {
          auto [t2_ptr, t3_ptr, x] =
              std::move(std::get<_after_first_ternary_sum>(_popped));
          _stack.pop_back();
          const ternary &t2 = *t2_ptr;
          const ternary &t3 = *t3_ptr;
          _stack.emplace_back(_after_second_ternary_sum{&t3, x, _result});
          _stack.emplace_back(_call{t2_ptr});
        } else if (std::holds_alternative<_after_second_ternary_sum>(_popped)) {
          auto [t3_ptr, x, ternary_sum_result] =
              std::move(std::get<_after_second_ternary_sum>(_popped));
          _stack.pop_back();
          const ternary &t3 = *t3_ptr;
          _stack.emplace_back(
              _after_third_ternary_sum{x, ternary_sum_result, _result});
          _stack.emplace_back(_call{t3_ptr});
        } else {
          auto [x, ternary_sum_result_0, ternary_sum_result_1] =
              std::move(std::get<_after_third_ternary_sum>(_popped));
          _stack.pop_back();
          _result =
              x + (ternary_sum_result_0 + (ternary_sum_result_1 + _result));
        }
      }
      return _result;
    }

    template <typename P, typename F1> P ternary_rec(P f, F1 &&f0) const {
      return this->template ternary_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P ternary_rect(P f, F1 &&f0) const {
      const ternary *_self = this;

      // Explicit stack for the non-tail recursion of ternary_rect.
      struct _call {
        const ternary *_self;
      };

      struct _after_first_ternary_rect {
        std::shared_ptr<ternary> t0;
        const ternary *t1;
        const ternary *t2;
        uint64_t n;
      };

      struct _after_second_ternary_rect {
        std::shared_ptr<ternary> t0;
        const ternary *t1;
        const ternary *t2;
        uint64_t n;
        P ternary_rect_result;
      };

      struct _after_third_ternary_rect {
        std::shared_ptr<ternary> t0;
        const ternary *t1;
        const ternary *t2;
        uint64_t n;
        P ternary_rect_result_0;
        P ternary_rect_result_1;
      };

      using _frame =
          std::variant<_call, _after_first_ternary_rect,
                       _after_second_ternary_rect, _after_third_ternary_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<ternary::TLeaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[t0, t1, t2, n] = std::get<ternary::TNode>(_sv.v());
            _stack.emplace_back(
                _after_first_ternary_rect{t0, t1.get(), t2.get(), n});
            _stack.emplace_back(_call{t0.get()});
          }
        } else if (std::holds_alternative<_after_first_ternary_rect>(_popped)) {
          auto [t0, t1_ptr, t2_ptr, n] =
              std::move(std::get<_after_first_ternary_rect>(_popped));
          _stack.pop_back();
          const ternary &t1 = *t1_ptr;
          const ternary &t2 = *t2_ptr;
          _stack.emplace_back(_after_second_ternary_rect{
              std::move(t0), &t1, &t2, n, std::move(_result)});
          _stack.emplace_back(_call{t1_ptr});
        } else if (std::holds_alternative<_after_second_ternary_rect>(_popped)) {
          auto [t0, t1_ptr, t2_ptr, n, ternary_rect_result] =
              std::move(std::get<_after_second_ternary_rect>(_popped));
          _stack.pop_back();
          const ternary &t1 = *t1_ptr;
          const ternary &t2 = *t2_ptr;
          _stack.emplace_back(_after_third_ternary_rect{
              std::move(t0), &t1, &t2, n, std::move(ternary_rect_result),
              std::move(_result)});
          _stack.emplace_back(_call{t2_ptr});
        } else {
          auto [t0, t1_ptr, t2_ptr, n, ternary_rect_result_0,
                ternary_rect_result_1] =
              std::move(std::get<_after_third_ternary_rect>(_popped));
          _stack.pop_back();
          const ternary &t1 = *t1_ptr;
          const ternary &t2 = *t2_ptr;
          _result =
              f0(*t0, std::move(ternary_rect_result_0), t1,
                 std::move(ternary_rect_result_1), t2, std::move(_result), n);
        }
      }
      return _result;
    }
  };

  /// Rose tree: a tree with variable number of children.
  struct rose {
    // TYPES
    struct RNode {
      uint64_t a0;
      std::shared_ptr<List<rose>> a1;
    };

    using variant_t = std::variant<RNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    rose() {}

    explicit rose(RNode _v) : v_(std::move(_v)) {}

    static rose rnode(uint64_t a0, List<rose> a1) {
      return rose(RNode{a0, std::make_shared<List<rose>>(std::move(a1))});
    }

    // MANIPULATORS
    ~rose() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<std::shared_ptr<rose>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<RNode>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a1.get();
            while (std::holds_alternative<List<rose>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<rose>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<rose>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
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

    rose(const rose &) = default;
    rose &operator=(const rose &) = default;
    rose(rose &&) = default;
    rose &operator=(rose &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// `rose_depth t` computes the depth of a rose tree.
    uint64_t rose_depth() const {
      const auto &[_, children] = std::get<rose::RNode>(this->v());
      return depth_rose_list_fuel(1000, *children) + 1;
    }

    /// `rose_flatten t` flattens a rose tree to a list (pre-order).
    List<uint64_t> rose_flatten() const {
      const auto &[x, children] = std::get<rose::RNode>(this->v());
      return List<uint64_t>::cons(x, flatten_rose_list_fuel(1000, *children));
    }

    /// `rose_map f t` applies f to all values in a rose tree.
    ///
    /// @tparam F0 callable for parameter @p f
    template <typename F0>
      requires std::is_invocable_r_v<uint64_t, F0 &, const uint64_t &>
    rose rose_map(F0 &&f) const {
      const auto &[x, children] = std::get<rose::RNode>(this->v());
      return rose::rnode(f(x), map_rose_list_fuel(1000, f, *children));
    }

    /// `rose_sum t` sums all values in a rose tree.
    uint64_t rose_sum() const {
      const auto &[x, children] = std::get<rose::RNode>(this->v());
      return x + sum_rose_list_fuel(1000, *children);
    }

    template <typename P, typename F0> P rose_rec(F0 &&f) const {
      return this->template rose_rect<P>(f);
    }

    template <typename P, typename F0> P rose_rect(F0 &&f) const {
      const auto &[n, l] = std::get<rose::RNode>(this->v());
      return f(n, *l);
    }
  };

  /// Helper: sum all values in a list of rose trees (processes both tree and
  /// list levels in one recursive function to enable full loopification).
  static uint64_t sum_rose_list_fuel(uint64_t fuel, const List<rose> &cs);

  /// Helper: map function over all values in a list of rose trees.
  ///
  /// @tparam F1 callable for parameter @p f
  template <typename F1>
    requires std::is_invocable_r_v<uint64_t, F1 &, uint64_t &>
  static List<rose> map_rose_list_fuel(uint64_t fuel, F1 &&f,
                                       const List<rose> &cs) {
    // Explicit stack for the non-tail recursion of map_rose_list_fuel.
    struct _call {
      const List<rose> *cs;
      uint64_t fuel;
    };

    struct _after_first_map_rose_list_fuel {
      uint64_t g;
      const List<rose> *rest;
      uint64_t x;
    };

    struct _after_second_map_rose_list_fuel {
      uint64_t x;
      List<rose> map_rose_list_fuel_result;
    };

    using _frame = std::variant<_call, _after_first_map_rose_list_fuel,
                                _after_second_map_rose_list_fuel>;
    List<rose> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&cs, fuel});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [cs_ptr, fuel] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<rose> &cs = *cs_ptr;
        if (fuel == 0) {
          _result = List<rose>::nil();
        } else {
          uint64_t g = fuel - 1;
          if (std::holds_alternative<List<rose>::Nil>(cs.v())) {
            _result = List<rose>::nil();
          } else {
            const auto &[c, rest] = std::get<List<rose>::Cons>(cs.v());
            const auto &[x, children] = std::get<rose::RNode>(c.v());
            _stack.emplace_back(
                _after_first_map_rose_list_fuel{g, rest.get(), x});
            _stack.emplace_back(_call{children.get(), g});
          }
        }
      } else if (
              std::holds_alternative<_after_first_map_rose_list_fuel>(_popped)) {
        auto [g, rest_ptr, x] =
            std::move(std::get<_after_first_map_rose_list_fuel>(_popped));
        _stack.pop_back();
        const List<rose> &rest = *rest_ptr;
        _stack.emplace_back(
            _after_second_map_rose_list_fuel{x, std::move(_result)});
        _stack.emplace_back(_call{&rest, g});
      } else {
        auto [x, map_rose_list_fuel_result] =
            std::move(std::get<_after_second_map_rose_list_fuel>(_popped));
        _stack.pop_back();
        _result = List<rose>::cons(
            rose::rnode(f(x), std::move(map_rose_list_fuel_result)),
            std::move(_result));
      }
    }
    return _result;
  }

  /// Helper: flatten a list of rose trees to a flat list of nats.
  static List<uint64_t> flatten_rose_list_fuel(uint64_t fuel,
                                               const List<rose> &cs);
  /// Helper: compute maximum depth among a list of rose trees.
  static uint64_t depth_rose_list_fuel(uint64_t fuel, const List<rose> &cs);
  /// `tree_max t1 t2` element-wise maximum of two trees.
  static tree<uint64_t> tree_max(const tree<uint64_t> &t1,
                                 const tree<uint64_t> &t2);
  /// Helper: extract values from trees.
  static List<uint64_t> extract_tree_values(const List<tree<uint64_t>> &ts);
  /// Helper: extract children from trees.
  static List<tree<uint64_t>>
  extract_tree_children(const List<tree<uint64_t>> &ts);
  /// `tree_levels t` returns list of lists, one per level (breadth-first).
  static List<List<uint64_t>>
  tree_levels_fuel(uint64_t fuel, const List<tree<uint64_t>> &trees);
  static List<List<uint64_t>> tree_levels(const tree<uint64_t> &t);
  /// `count_nodes t` returns tuple (node_count, sum_of_values).
  static std::pair<uint64_t, uint64_t> count_nodes(const tree<uint64_t> &t);
  /// Helper: append two lists of lists.
  static List<List<uint64_t>> append_list_lists(const List<List<uint64_t>> &l1,
                                                List<List<uint64_t>> l2);
  /// Helper: prepend value to all lists in a list of lists.
  static List<List<uint64_t>> map_cons_to_all(uint64_t x,
                                              const List<List<uint64_t>> &lsts);
  /// `paths t` returns all root-to-leaf paths in tree.
  static List<List<uint64_t>> paths(const tree<uint64_t> &t);
  /// `collect_sorted t` collects and sorts all tree values.
  static List<uint64_t> collect_unsorted(const tree<uint64_t> &t);
  /// Simple insertion sort for collect_sorted.
  static List<uint64_t> insert_sorted(uint64_t x, const List<uint64_t> &l);
  static List<uint64_t> sort_list(const List<uint64_t> &l);
  static List<uint64_t> collect_sorted(const tree<uint64_t> &t);

  /// `or_search p t` searches tree for element satisfying predicate.
  template <typename F0>
  static bool or_search(F0 &&p, const tree<uint64_t> &t) {
    // Explicit stack for the non-tail recursion of or_search.
    struct _call {
      const tree<uint64_t> *t;
    };

    struct _after_first_or_search {
      const tree<uint64_t> *r;
    };

    struct _after_second_or_search {
      bool or_search_result;
    };

    using _frame =
        std::variant<_call, _after_first_or_search, _after_second_or_search>;
    bool _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&t});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [t_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<uint64_t> &t = *t_ptr;
        if (std::holds_alternative<tree<uint64_t>::Leaf>(t.v())) {
          _result = false;
        } else {
          const auto &[l, x, r] = std::get<tree<uint64_t>::Node>(t.v());
          if (p(x)) {
            _result = true;
          } else {
            _stack.emplace_back(_after_first_or_search{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        }
      } else if (std::holds_alternative<_after_first_or_search>(_popped)) {
        auto [r_ptr] = std::move(std::get<_after_first_or_search>(_popped));
        _stack.pop_back();
        const tree<uint64_t> &r = *r_ptr;
        _stack.emplace_back(_after_second_or_search{_result});
        _stack.emplace_back(_call{&r});
      } else {
        auto [or_search_result] =
            std::move(std::get<_after_second_or_search>(_popped));
        _stack.pop_back();
        _result = or_search_result || _result;
      }
    }
    return _result;
  }

  struct quadtree {
    // TYPES
    struct QLeaf {
      uint64_t a0;
    };

    struct Quad {
      std::shared_ptr<quadtree> a0;
      std::shared_ptr<quadtree> a1;
      std::shared_ptr<quadtree> a2;
      std::shared_ptr<quadtree> a3;
    };

    using variant_t = std::variant<QLeaf, Quad>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    quadtree() {}

    explicit quadtree(QLeaf _v) : v_(std::move(_v)) {}

    explicit quadtree(Quad _v) : v_(std::move(_v)) {}

    static quadtree qleaf(uint64_t a0) { return quadtree(QLeaf{a0}); }

    static quadtree quad(crane::shared_child_slot<quadtree> a0,
                         crane::shared_child_slot<quadtree> a1,
                         crane::shared_child_slot<quadtree> a2,
                         crane::shared_child_slot<quadtree> a3) {
      return quadtree(Quad{a0.take(), a1.take(), a2.take(), a3.take()});
    }

    // MANIPULATORS
    ~quadtree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<QLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Quad>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1) ||
              (_alt->a3 && _alt->a3.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<quadtree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Quad>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
          }
          if (_alt->a3 && _alt->a3.use_count() == 1) {
            _stack.push_back(std::move(_alt->a3));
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

    quadtree(const quadtree &) = default;
    quadtree &operator=(const quadtree &) = default;
    quadtree(quadtree &&) = default;
    quadtree &operator=(quadtree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// `quad_depth t` computes depth of quadtree.
    uint64_t quad_depth() const {
      const quadtree *_self = this;

      // Explicit stack for the non-tail recursion of quad_depth.
      struct _call {
        const quadtree *_self;
      };

      struct _after_first_quad_depth {
        const quadtree *ne;
        const quadtree *sw;
        const quadtree *se;
      };

      struct _after_second_quad_depth {
        const quadtree *sw;
        const quadtree *se;
        uint64_t quad_depth_result;
      };

      struct _after_third_quad_depth {
        const quadtree *se;
        uint64_t quad_depth_result_0;
        uint64_t quad_depth_result_1;
      };

      struct _after_fourth_quad_depth {
        uint64_t quad_depth_result_0;
        uint64_t quad_depth_result_1;
        uint64_t quad_depth_result_2;
      };

      using _frame =
          std::variant<_call, _after_first_quad_depth, _after_second_quad_depth,
                       _after_third_quad_depth, _after_fourth_quad_depth>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<quadtree::QLeaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[nw, ne, sw, se] = std::get<quadtree::Quad>(_sv.v());
            _stack.emplace_back(
                _after_first_quad_depth{ne.get(), sw.get(), se.get()});
            _stack.emplace_back(_call{nw.get()});
          }
        } else if (std::holds_alternative<_after_first_quad_depth>(_popped)) {
          auto [ne_ptr, sw_ptr, se_ptr] =
              std::move(std::get<_after_first_quad_depth>(_popped));
          _stack.pop_back();
          const quadtree &ne = *ne_ptr;
          const quadtree &sw = *sw_ptr;
          const quadtree &se = *se_ptr;
          _stack.emplace_back(_after_second_quad_depth{&sw, &se, _result});
          _stack.emplace_back(_call{ne_ptr});
        } else if (std::holds_alternative<_after_second_quad_depth>(_popped)) {
          auto [sw_ptr, se_ptr, quad_depth_result] =
              std::move(std::get<_after_second_quad_depth>(_popped));
          _stack.pop_back();
          const quadtree &sw = *sw_ptr;
          const quadtree &se = *se_ptr;
          _stack.emplace_back(
              _after_third_quad_depth{&se, quad_depth_result, _result});
          _stack.emplace_back(_call{sw_ptr});
        } else if (std::holds_alternative<_after_third_quad_depth>(_popped)) {
          auto [se_ptr, quad_depth_result_0, quad_depth_result_1] =
              std::move(std::get<_after_third_quad_depth>(_popped));
          _stack.pop_back();
          const quadtree &se = *se_ptr;
          _stack.emplace_back(_after_fourth_quad_depth{
              quad_depth_result_0, quad_depth_result_1, _result});
          _stack.emplace_back(_call{se_ptr});
        } else {
          auto [quad_depth_result_0, quad_depth_result_1, quad_depth_result_2] =
              std::move(std::get<_after_fourth_quad_depth>(_popped));
          _stack.pop_back();
          _result = max4_impl(quad_depth_result_0, quad_depth_result_1,
                              quad_depth_result_2, _result) +
                    1;
        }
      }
      return _result;
    }

    /// `quad_sum t` sums all values in a quadtree.
    uint64_t quad_sum() const {
      const quadtree *_self = this;

      // Explicit stack for the non-tail recursion of quad_sum.
      struct _call {
        const quadtree *_self;
      };

      struct _after_first_quad_sum {
        const quadtree *ne;
        const quadtree *sw;
        const quadtree *se;
      };

      struct _after_second_quad_sum {
        const quadtree *sw;
        const quadtree *se;
        uint64_t quad_sum_result;
      };

      struct _after_third_quad_sum {
        const quadtree *se;
        uint64_t quad_sum_result_0;
        uint64_t quad_sum_result_1;
      };

      struct _after_fourth_quad_sum {
        uint64_t quad_sum_result_0;
        uint64_t quad_sum_result_1;
        uint64_t quad_sum_result_2;
      };

      using _frame =
          std::variant<_call, _after_first_quad_sum, _after_second_quad_sum,
                       _after_third_quad_sum, _after_fourth_quad_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<quadtree::QLeaf>(_sv.v())) {
            const auto &[x] = std::get<quadtree::QLeaf>(_sv.v());
            _result = std::move(x);
          } else {
            const auto &[nw, ne, sw, se] = std::get<quadtree::Quad>(_sv.v());
            _stack.emplace_back(
                _after_first_quad_sum{ne.get(), sw.get(), se.get()});
            _stack.emplace_back(_call{nw.get()});
          }
        } else if (std::holds_alternative<_after_first_quad_sum>(_popped)) {
          auto [ne_ptr, sw_ptr, se_ptr] =
              std::move(std::get<_after_first_quad_sum>(_popped));
          _stack.pop_back();
          const quadtree &ne = *ne_ptr;
          const quadtree &sw = *sw_ptr;
          const quadtree &se = *se_ptr;
          _stack.emplace_back(_after_second_quad_sum{&sw, &se, _result});
          _stack.emplace_back(_call{ne_ptr});
        } else if (std::holds_alternative<_after_second_quad_sum>(_popped)) {
          auto [sw_ptr, se_ptr, quad_sum_result] =
              std::move(std::get<_after_second_quad_sum>(_popped));
          _stack.pop_back();
          const quadtree &sw = *sw_ptr;
          const quadtree &se = *se_ptr;
          _stack.emplace_back(
              _after_third_quad_sum{&se, quad_sum_result, _result});
          _stack.emplace_back(_call{sw_ptr});
        } else if (std::holds_alternative<_after_third_quad_sum>(_popped)) {
          auto [se_ptr, quad_sum_result_0, quad_sum_result_1] =
              std::move(std::get<_after_third_quad_sum>(_popped));
          _stack.pop_back();
          const quadtree &se = *se_ptr;
          _stack.emplace_back(
              _after_fourth_quad_sum{quad_sum_result_0, quad_sum_result_1,
                                     _result});
          _stack.emplace_back(_call{se_ptr});
        } else {
          auto [quad_sum_result_0, quad_sum_result_1, quad_sum_result_2] =
              std::move(std::get<_after_fourth_quad_sum>(_popped));
          _stack.pop_back();
          _result = quad_sum_result_0 +
                    (quad_sum_result_1 + (quad_sum_result_2 + _result));
        }
      }
      return _result;
    }

    template <typename P, typename F0, typename F1>
    P quadtree_rec(F0 &&f, F1 &&f0) const {
      return this->template quadtree_rect<P>(f, f0);
    }

    template <typename P, typename F0, typename F1>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P quadtree_rect(F0 &&f, F1 &&f0) const {
      const quadtree *_self = this;

      // Explicit stack for the non-tail recursion of quadtree_rect.
      struct _call {
        const quadtree *_self;
      };

      struct _after_first_quadtree_rect {
        std::shared_ptr<quadtree> q0;
        const quadtree *q1;
        const quadtree *q2;
        const quadtree *q3;
      };

      struct _after_second_quadtree_rect {
        std::shared_ptr<quadtree> q0;
        const quadtree *q1;
        const quadtree *q2;
        const quadtree *q3;
        P quadtree_rect_result;
      };

      struct _after_third_quadtree_rect {
        std::shared_ptr<quadtree> q0;
        const quadtree *q1;
        const quadtree *q2;
        const quadtree *q3;
        P quadtree_rect_result_0;
        P quadtree_rect_result_1;
      };

      struct _after_fourth_quadtree_rect {
        std::shared_ptr<quadtree> q0;
        const quadtree *q1;
        const quadtree *q2;
        const quadtree *q3;
        P quadtree_rect_result_0;
        P quadtree_rect_result_1;
        P quadtree_rect_result_2;
      };

      using _frame = std::variant<
          _call, _after_first_quadtree_rect, _after_second_quadtree_rect,
          _after_third_quadtree_rect, _after_fourth_quadtree_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<quadtree::QLeaf>(_sv.v())) {
            const auto &[n] = std::get<quadtree::QLeaf>(_sv.v());
            _result = f(n);
          } else {
            const auto &[q0, q1, q2, q3] = std::get<quadtree::Quad>(_sv.v());
            _stack.emplace_back(
                _after_first_quadtree_rect{q0, q1.get(), q2.get(), q3.get()});
            _stack.emplace_back(_call{q0.get()});
          }
        } else if (std::holds_alternative<_after_first_quadtree_rect>(_popped)) {
          auto [q0, q1_ptr, q2_ptr, q3_ptr] =
              std::move(std::get<_after_first_quadtree_rect>(_popped));
          _stack.pop_back();
          const quadtree &q1 = *q1_ptr;
          const quadtree &q2 = *q2_ptr;
          const quadtree &q3 = *q3_ptr;
          _stack.emplace_back(_after_second_quadtree_rect{
              std::move(q0), &q1, &q2, &q3, std::move(_result)});
          _stack.emplace_back(_call{q1_ptr});
        } else if (std::holds_alternative<_after_second_quadtree_rect>(_popped)) {
          auto [q0, q1_ptr, q2_ptr, q3_ptr, quadtree_rect_result] =
              std::move(std::get<_after_second_quadtree_rect>(_popped));
          _stack.pop_back();
          const quadtree &q1 = *q1_ptr;
          const quadtree &q2 = *q2_ptr;
          const quadtree &q3 = *q3_ptr;
          _stack.emplace_back(_after_third_quadtree_rect{
              std::move(q0), &q1, &q2, &q3, std::move(quadtree_rect_result),
              std::move(_result)});
          _stack.emplace_back(_call{q2_ptr});
        } else if (std::holds_alternative<_after_third_quadtree_rect>(_popped)) {
          auto [q0, q1_ptr, q2_ptr, q3_ptr, quadtree_rect_result_0,
                quadtree_rect_result_1] =
              std::move(std::get<_after_third_quadtree_rect>(_popped));
          _stack.pop_back();
          const quadtree &q1 = *q1_ptr;
          const quadtree &q2 = *q2_ptr;
          const quadtree &q3 = *q3_ptr;
          _stack.emplace_back(_after_fourth_quadtree_rect{
              std::move(q0), &q1, &q2, &q3, std::move(quadtree_rect_result_0),
              std::move(quadtree_rect_result_1), std::move(_result)});
          _stack.emplace_back(_call{q3_ptr});
        } else {
          auto [q0, q1_ptr, q2_ptr, q3_ptr, quadtree_rect_result_0,
                quadtree_rect_result_1, quadtree_rect_result_2] =
              std::move(std::get<_after_fourth_quadtree_rect>(_popped));
          _stack.pop_back();
          const quadtree &q1 = *q1_ptr;
          const quadtree &q2 = *q2_ptr;
          const quadtree &q3 = *q3_ptr;
          _result =
              f0(*q0, std::move(quadtree_rect_result_0), q1,
                 std::move(quadtree_rect_result_1), q2,
                 std::move(quadtree_rect_result_2), q3, std::move(_result));
        }
      }
      return _result;
    }
  };

  /// Helper: max of 4 values using nested max.
  static uint64_t max4_impl(uint64_t a, uint64_t b, uint64_t c, uint64_t d);

  /// Simple binary tree with values only at leaves.
  struct simple_tree {
    // TYPES
    struct SLeaf {
      uint64_t a0;
    };

    struct SNode {
      std::shared_ptr<simple_tree> a0;
      std::shared_ptr<simple_tree> a1;
    };

    using variant_t = std::variant<SLeaf, SNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    simple_tree() {}

    explicit simple_tree(SLeaf _v) : v_(std::move(_v)) {}

    explicit simple_tree(SNode _v) : v_(std::move(_v)) {}

    static simple_tree sleaf(uint64_t a0) { return simple_tree(SLeaf{a0}); }

    static simple_tree snode(crane::shared_child_slot<simple_tree> a0,
                             crane::shared_child_slot<simple_tree> a1) {
      return simple_tree(SNode{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~simple_tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<SLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<SNode>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<simple_tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<SNode>(&_v)) {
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

    simple_tree(const simple_tree &) = default;
    simple_tree &operator=(const simple_tree &) = default;
    simple_tree(simple_tree &&) = default;
    simple_tree &operator=(simple_tree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// `count_paths_simple t n` counts paths with sum n (simpler variant).
    uint64_t count_paths_simple(uint64_t n) const {
      const simple_tree *_self = this;

      // Explicit stack for the non-tail recursion of count_paths_simple.
      struct _call {
        const simple_tree *_self;
        uint64_t n;
      };

      struct _after_first_count_paths_simple {
        uint64_t n;
        const simple_tree *r;
      };

      struct _after_second_count_paths_simple {
        uint64_t count_paths_simple_result;
      };

      using _frame = std::variant<_call, _after_first_count_paths_simple,
                                  _after_second_count_paths_simple>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, n});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, n] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<simple_tree::SLeaf>(_sv.v())) {
            const auto &[x] = std::get<simple_tree::SLeaf>(_sv.v());
            if (x == n) {
              _result = 1;
            } else {
              _result = 0;
            }
          } else {
            const auto &[l, r] = std::get<simple_tree::SNode>(_sv.v());
            if (n <= UINT64_C(0)) {
              _result = 0;
            } else {
              _stack.emplace_back(_after_first_count_paths_simple{n, r.get()});
              _stack.emplace_back(
                  _call{l.get(), std::sub_sat<uint64_t>(n, UINT64_C(1))});
            }
          }
        } else if (std::holds_alternative<_after_first_count_paths_simple>(
                       _popped)) {
          auto [n, r_ptr] =
              std::move(std::get<_after_first_count_paths_simple>(_popped));
          _stack.pop_back();
          const simple_tree &r = *r_ptr;
          _stack.emplace_back(_after_second_count_paths_simple{_result});
          _stack.emplace_back(
              _call{r_ptr, std::sub_sat<uint64_t>(n, UINT64_C(1))});
        } else {
          auto [count_paths_simple_result] =
              std::move(std::get<_after_second_count_paths_simple>(_popped));
          _stack.pop_back();
          _result = count_paths_simple_result + _result;
        }
      }
      return _result;
    }

    /// `simple_tree_sum t` sums all leaf values.
    uint64_t simple_tree_sum() const {
      const simple_tree *_self = this;

      // Explicit stack for the non-tail recursion of simple_tree_sum.
      struct _call {
        const simple_tree *_self;
      };

      struct _after_first_simple_tree_sum {
        const simple_tree *r;
      };

      struct _after_second_simple_tree_sum {
        uint64_t simple_tree_sum_result;
      };

      using _frame = std::variant<_call, _after_first_simple_tree_sum,
                                  _after_second_simple_tree_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<simple_tree::SLeaf>(_sv.v())) {
            const auto &[x] = std::get<simple_tree::SLeaf>(_sv.v());
            _result = std::move(x);
          } else {
            const auto &[l, r] = std::get<simple_tree::SNode>(_sv.v());
            _stack.emplace_back(_after_first_simple_tree_sum{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (
                std::holds_alternative<_after_first_simple_tree_sum>(_popped)) {
          auto [r_ptr] =
              std::move(std::get<_after_first_simple_tree_sum>(_popped));
          _stack.pop_back();
          const simple_tree &r = *r_ptr;
          _stack.emplace_back(_after_second_simple_tree_sum{_result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [simple_tree_sum_result] =
              std::move(std::get<_after_second_simple_tree_sum>(_popped));
          _stack.pop_back();
          _result = simple_tree_sum_result + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F0, typename F1>
    P simple_tree_rec(F0 &&f, F1 &&f0) const {
      return this->template simple_tree_rect<P>(f, f0);
    }

    template <typename P, typename F0, typename F1>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P simple_tree_rect(F0 &&f, F1 &&f0) const {
      const simple_tree *_self = this;

      // Explicit stack for the non-tail recursion of simple_tree_rect.
      struct _call {
        const simple_tree *_self;
      };

      struct _after_first_simple_tree_rect {
        std::shared_ptr<simple_tree> s0;
        const simple_tree *s1;
      };

      struct _after_second_simple_tree_rect {
        std::shared_ptr<simple_tree> s0;
        const simple_tree *s1;
        P simple_tree_rect_result;
      };

      using _frame = std::variant<_call, _after_first_simple_tree_rect,
                                  _after_second_simple_tree_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<simple_tree::SLeaf>(_sv.v())) {
            const auto &[n] = std::get<simple_tree::SLeaf>(_sv.v());
            _result = f(n);
          } else {
            const auto &[s0, s1] = std::get<simple_tree::SNode>(_sv.v());
            _stack.emplace_back(_after_first_simple_tree_rect{s0, s1.get()});
            _stack.emplace_back(_call{s0.get()});
          }
        } else if (
                std::holds_alternative<_after_first_simple_tree_rect>(_popped)) {
          auto [s0, s1_ptr] =
              std::move(std::get<_after_first_simple_tree_rect>(_popped));
          _stack.pop_back();
          const simple_tree &s1 = *s1_ptr;
          _stack.emplace_back(
              _after_second_simple_tree_rect{std::move(s0), &s1,
                                             std::move(_result)});
          _stack.emplace_back(_call{s1_ptr});
        } else {
          auto [s0, s1_ptr, simple_tree_rect_result] =
              std::move(std::get<_after_second_simple_tree_rect>(_popped));
          _stack.pop_back();
          const simple_tree &s1 = *s1_ptr;
          _result = f0(*s0, std::move(simple_tree_rect_result), s1,
                       std::move(_result));
        }
      }
      return _result;
    }
  };

  /// Helper: compute minimum of three values.
  static uint64_t min3(uint64_t a, uint64_t b, uint64_t c);
  /// Helper: compute maximum of three values.
  static uint64_t max3(uint64_t a, uint64_t b, uint64_t c);
  /// `tree_min_max t` finds minimum and maximum values in tree.
  static std::pair<uint64_t, uint64_t> tree_min_max(const tree<uint64_t> &t);
  /// `all_paths_sum t` sums all root-to-leaf path sums.
  static uint64_t all_paths_sum(const tree<uint64_t> &t);
  /// `tree_contains x t` checks if value exists in tree.
  static bool tree_contains(uint64_t x, const tree<uint64_t> &t);
};
