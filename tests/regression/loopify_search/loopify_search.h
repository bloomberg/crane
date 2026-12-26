#pragma once
/// @file

#include "crane_fn.h"
#include "saturating.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <stdexcept>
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

  template <typename U>
  explicit List(crane::source_node<List<U>> _node)
      : v_([&](const List<U> &_other) -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  List(const List<U> &_other) : List(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](List<A> &_to, const List<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename List<U>::Cons>(&_from.v())) {
            if (_src->l) {
              std::get<Cons>(_to.v_mut())
                  .l = std::make_shared<List<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Cons>(_to.v_mut()).l, _src->l);
            }
          }
        });
  }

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

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

/// Consolidated search and optimization algorithms.
struct LoopifySearch {
  /// Internal helper: list length.
  template <typename A> static uint64_t len_impl(const List<A> &l) {
    std::size_t _pending = 0;
    const List<A> *cur_l = &l;
    while (const auto *c = std::get_if<typename List<A>::Cons>(&cur_l->v())) {
      const auto &[_, xs] = *c;
      ++_pending;
      cur_l = xs.get();
    }
    return _pending;
  }

  /// `knapsack capacity items` solves 0/1 knapsack problem. Items are (weight,
  /// value) pairs.
  static uint64_t
  knapsack_fuel(uint64_t fuel, uint64_t capacity,
                const List<std::pair<uint64_t, uint64_t>> &items);
  static uint64_t knapsack(uint64_t capacity,
                           const List<std::pair<uint64_t, uint64_t>> &items);
  /// `majority l` finds majority element using Boyer-Moore algorithm. Returns
  /// (candidate, count).
  static std::pair<uint64_t, uint64_t> majority(const List<uint64_t> &l);
  /// `longest_increasing_subseq l` finds a longest increasing subsequence
  /// (greedy).
  static List<uint64_t> longest_increasing_subseq(const List<uint64_t> &l);

  /// `maximum_by cmp l` finds maximum element by custom comparator. cmp x y
  /// returns: 0 if x=y, 1 if x\>y, 2 if x\<y.
  template <typename F>
  static uint64_t maximum_by(F &&cmp, const List<uint64_t> &l) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_maximum_by {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_maximum_by>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const List<uint64_t> &l = *std::get<_call>(_popped).l;
        _stack.pop_back();
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = 0;
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
            _result = std::move(x);
          } else {
            _stack.emplace_back(_after_maximum_by{x});
            _stack.emplace_back(_call{xs.get()});
          }
        }
      } else {
        auto [x] = std::move(std::get<_after_maximum_by>(_popped));
        _stack.pop_back();
        uint64_t m = _result;
        if (cmp(x, m) == 1) {
          _result = x;
        } else {
          _result = m;
        }
      }
    }
    return _result;
  }

  /// Helper for binary search: get nth element.
  static uint64_t nth_impl(uint64_t n, const List<uint64_t> &l);
  /// Helper for binary search: take first k elements.
  static List<uint64_t> take_impl(uint64_t k, const List<uint64_t> &l);
  /// Helper for binary search: drop first k elements.
  static List<uint64_t> drop_impl(uint64_t k, const List<uint64_t> &l);
  /// `binary_search_fuel target sorted_list` searches for target in sorted
  /// list. Returns true if found.
  static bool binary_search_fuel(uint64_t fuel, uint64_t target,
                                 const List<uint64_t> &l);
  static bool binary_search(uint64_t target, const List<uint64_t> &l);
  /// `longest_run l` finds the longest run of consecutive equal elements.
  static List<uint64_t> longest_run_aux(List<uint64_t> current_run,
                                        List<uint64_t> best_run,
                                        const List<uint64_t> &l);
  static List<uint64_t> longest_run(const List<uint64_t> &l);
  /// `collatz n` computes Collatz sequence length (not the list).
  static uint64_t collatz_fuel(uint64_t fuel, uint64_t n);
  static uint64_t collatz(uint64_t n);
  /// `lis l` simple longest increasing subsequence (greedy approach).
  static List<uint64_t> lis(const List<uint64_t> &l);
  /// `subset_sum target l` checks if any subset sums to target.
  static bool subset_sum_fuel(uint64_t fuel, uint64_t target,
                              const List<uint64_t> &l);
  static bool subset_sum(uint64_t target, const List<uint64_t> &l);

  /// Helper: filter predicate.
  template <typename F>
  static List<uint64_t> filter_impl(F &&p, const List<uint64_t> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<uint64_t>> _root{};
    std::shared_ptr<List<uint64_t>> *_write = nullptr;
    const List<uint64_t> *cur_l = &l;
    while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
      const auto &[x, xs] = *c;
      if (p(x)) {
        auto _cell = List<uint64_t>::Cons(x, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      }
      cur_l = xs.get();
    }
    auto _value = List<uint64_t>::nil();
    (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  /// `sieve l` removes multiples (simplified sieve of Eratosthenes).
  static List<uint64_t> sieve_fuel(uint64_t fuel, const List<uint64_t> &l);
  static List<uint64_t> sieve(const List<uint64_t> &l);
  /// Helper: check if element is in list.
  static bool elem_impl(uint64_t x, const List<uint64_t> &l);
  /// `nub l` removes duplicates from list.
  static List<uint64_t> nub_fuel(uint64_t fuel, const List<uint64_t> &l);
  static List<uint64_t> nub(const List<uint64_t> &l);
  /// `remove_duplicates l` removes all duplicate elements.
  static List<uint64_t> remove_duplicates_fuel(uint64_t fuel,
                                               const List<uint64_t> &l);
  static List<uint64_t> remove_duplicates(const List<uint64_t> &l);
  /// `quicksort l` sorts list using quicksort with filter-based partitioning.
  static List<uint64_t> quicksort_fuel(uint64_t fuel, const List<uint64_t> &l);
  static List<uint64_t> quicksort(const List<uint64_t> &l);
  /// Helper: split list into two roughly equal parts.
  static std::pair<List<uint64_t>, List<uint64_t>>
  split_list(const List<uint64_t> &l);
  /// Helper: merge two sorted lists with fuel.
  static List<uint64_t>
  merge_sorted_fuel(uint64_t fuel, const List<uint64_t> &l1, List<uint64_t> l2);
  static List<uint64_t> merge_sorted(const List<uint64_t> &l1,
                                     List<uint64_t> l2);
  /// `merge_sort l` sorts list using merge sort.
  static List<uint64_t> merge_sort_fuel(uint64_t fuel, const List<uint64_t> &l);
  static List<uint64_t> merge_sort(const List<uint64_t> &l);
  /// Helper: remove first occurrence of x from list.
  static List<uint64_t> remove_first(uint64_t x, const List<uint64_t> &l);

  /// Helper: map function over list and concatenate results.
  template <typename F>
    requires std::is_invocable_r_v<List<List<uint64_t>>, F &, uint64_t &>
  static List<List<uint64_t>> concat_map(F &&f, const List<uint64_t> &l) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_concat_map {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_concat_map>;
    List<List<uint64_t>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const List<uint64_t> &l = *std::get<_call>(_popped).l;
        _stack.pop_back();
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = List<List<uint64_t>>::nil();
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_concat_map{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_concat_map>(_popped));
        _stack.pop_back();
        _result = f(x).app(std::move(_result));
      }
    }
    return _result;
  }

  /// Helper: map function that prepends element to each list.
  static List<List<uint64_t>> map_cons(uint64_t x,
                                       const List<List<uint64_t>> &lsts);
  /// `perms_choices_fuel fuel choices orig` generates permutations by iterating
  /// over choices. Single self-recursive function for full loopification. Match
  /// on `remaining` is hoisted out of let-binding.
  static List<List<uint64_t>>
  perms_choices_fuel(uint64_t fuel, const List<uint64_t> &choices,
                     const List<uint64_t> &orig);
  /// `permutations_fuel fuel l` generates all permutations of list.
  static List<List<uint64_t>> permutations_fuel(uint64_t fuel,
                                                const List<uint64_t> &l);
  static List<List<uint64_t>> permutations(const List<uint64_t> &l);
  /// `linear_search x l` finds index of first occurrence of x.
  static std::optional<uint64_t>
  linear_search_aux(uint64_t x, const List<uint64_t> &l, uint64_t idx);
  static std::optional<uint64_t> linear_search(uint64_t x,
                                               const List<uint64_t> &l);
  /// `all_indices x l` finds all indices where x occurs.
  static List<uint64_t> all_indices_aux(uint64_t x, const List<uint64_t> &l,
                                        uint64_t idx);
  static List<uint64_t> all_indices(uint64_t x, const List<uint64_t> &l);
  /// `min_element l` finds minimum element in list.
  static uint64_t min_element(const List<uint64_t> &l);

  /// Binary tree for search operations.
  struct btree {
    // TYPES
    struct BLeaf {
      uint64_t a0;
    };

    struct BNode {
      std::shared_ptr<btree> a0;
      std::shared_ptr<btree> a1;
    };

    using variant_t = std::variant<BLeaf, BNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    btree() {}

    explicit btree(BLeaf _v) : v_(std::move(_v)) {}

    explicit btree(BNode _v) : v_(std::move(_v)) {}

    static btree bleaf(uint64_t a0) { return btree(BLeaf{a0}); }

    static btree bnode(crane::shared_child_slot<btree> a0,
                       crane::shared_child_slot<btree> a1) {
      return btree(BNode{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~btree() {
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
      crane::small_vector<std::shared_ptr<btree>> _stack = {};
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

    btree(const btree &) = default;
    btree &operator=(const btree &) = default;
    btree(btree &&) = default;
    btree &operator=(btree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P btree_rect(F &&bLeaf, G &&bNode, const btree &b) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const btree *b;
    };

    struct _after_first_btree_rect {
      std::shared_ptr<btree> b0;
      const btree *b1;
    };

    struct _after_second_btree_rect {
      std::shared_ptr<btree> b0;
      const btree *b1;
      P btree_rect_result;
    };

    using _frame =
        std::variant<_call, _after_first_btree_rect, _after_second_btree_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&b});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const btree &b = *std::get<_call>(_popped).b;
        _stack.pop_back();
        if (std::holds_alternative<btree::BLeaf>(b.v())) {
          const auto &[n] = std::get<btree::BLeaf>(b.v());
          _result = bLeaf(n);
        } else {
          const auto &[b0, b1] = std::get<btree::BNode>(b.v());
          _stack.emplace_back(_after_first_btree_rect{b0, b1.get()});
          _stack.emplace_back(_call{b0.get()});
        }
      } else if (std::holds_alternative<_after_first_btree_rect>(_popped)) {
        const btree &b1 = *std::get<_after_first_btree_rect>(_popped).b1;
        auto [b0, _] = std::move(std::get<_after_first_btree_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_btree_rect{std::move(b0), &b1, std::move(_result)});
        _stack.emplace_back(_call{&b1});
      } else {
        const btree &b1 = *std::get<_after_second_btree_rect>(_popped).b1;
        auto [b0, _, btree_rect_result] =
            std::move(std::get<_after_second_btree_rect>(_popped));
        _stack.pop_back();
        _result =
            bNode(*b0, std::move(btree_rect_result), b1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G>
  static P btree_rec(F &&bLeaf, G &&bNode, const btree &b) {
    return btree_rect<P>(bLeaf, bNode, b);
  }

  /// `or_search p t` searches tree with || recursion.
  ///
  /// @tparam F callable for parameter @p p
  template <typename F>
    requires std::is_invocable_r_v<bool, F &, const uint64_t &>
  static bool or_search(F &&p, const btree &t) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const btree *t;
    };

    struct _after_first_or_search {
      const btree *r;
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
        const btree &t = *std::get<_call>(_popped).t;
        _stack.pop_back();
        if (std::holds_alternative<btree::BLeaf>(t.v())) {
          const auto &[x] = std::get<btree::BLeaf>(t.v());
          _result = p(x);
        } else {
          const auto &[l, r] = std::get<btree::BNode>(t.v());
          _stack.emplace_back(_after_first_or_search{r.get()});
          _stack.emplace_back(_call{l.get()});
        }
      } else if (std::holds_alternative<_after_first_or_search>(_popped)) {
        const btree &r = *std::get<_after_first_or_search>(_popped).r;
        _stack.pop_back();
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

  /// `find_indices p l` finds all indices where predicate holds.
  template <typename F>
  static List<uint64_t> find_indices_aux(F &&p, const List<uint64_t> &l,
                                         uint64_t idx) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<uint64_t>> _root{};
    std::shared_ptr<List<uint64_t>> *_write = nullptr;
    const List<uint64_t> *cur_l = &l;
    while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
      const auto &[x, xs] = *c;
      if (p(x)) {
        auto _cell = List<uint64_t>::Cons(idx, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      }
      ++idx;
      cur_l = xs.get();
    }
    auto _value = List<uint64_t>::nil();
    (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  template <typename F>
  static List<uint64_t> find_indices(F &&p, const List<uint64_t> &l) {
    return find_indices_aux(p, l, 0);
  }
};
