#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct MemSafetyProbe2 {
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

    /// TEST 18: Construct a tree using partial app results, then traverse it.
    tree build_from_partial() const {
      uint64_t v = this->sum_values(UINT64_C(0));
      return tree::node(tree::node(tree::leaf(), v, tree::leaf()), v,
                        tree::node(tree::leaf(), v, tree::leaf()));
    }

    /// TEST 16: Closure captured in a match branch that also destructs a tree.
    /// The closure captures a value-type match-bound field.
    uint64_t capture_in_branch(const tree &) const {
      if (std::holds_alternative<tree::Leaf>(this->v())) {
        return 0;
      } else {
        const auto &[l, v, r] = std::get<tree::Node>(this->v());
        crane::fn<uint64_t(uint64_t)> f =
            [&](uint64_t _x0) -> uint64_t { return l->sum_values(_x0); };
        return f(v) + r->sum_values(v);
      }
    }

    /// TEST 15: Multiple closures applied in sequence, each consuming a tree.
    uint64_t apply_chain(tree t2, const tree &t3, uint64_t x) const {
      crane::fn<uint64_t(uint64_t)> f1 =
          [&](uint64_t _x0) -> uint64_t { return this->sum_values(_x0); };
      crane::fn<uint64_t(uint64_t)> f2 =
          [&](uint64_t _x0) -> uint64_t { return t2.sum_values(_x0); };
      return t3.sum_values(f2(f1(x)));
    }

    /// TEST 14: Partial application stored in pair alongside tree.
    std::pair<crane::fn<uint64_t(uint64_t)>, tree> pair_closure_tree() const {
      tree _self_val = *this;
      return std::make_pair(
          crane::fn<uint64_t(uint64_t)>([=, _self_val = std::move(_self_val)](
              uint64_t _x0) -> uint64_t { return _self_val.sum_values(_x0); }),
          *this);
    }

    /// TEST 12: Value type cloned into pair, then both halves used with
    /// closures.
    uint64_t clone_and_close() const {
      std::pair<tree, tree> p = std::make_pair(*this, *this);
      crane::fn<uint64_t(uint64_t)> f = [=](uint64_t _x0) -> uint64_t {
        return std::move(p.first).sum_values(_x0);
      };
      crane::fn<uint64_t(uint64_t)> g = [&](uint64_t _x0) -> uint64_t {
        return std::move(p.second).sum_values(_x0);
      };
      return f(UINT64_C(1)) + g(UINT64_C(2));
    }

    /// TEST 11: Partial application used in BOTH branches of a match (only one
    /// branch executes).
    uint64_t branch_use(bool b) const {
      crane::fn<uint64_t(uint64_t)> f =
          [&](uint64_t _x0) -> uint64_t { return this->sum_values(_x0); };
      return b ? f(UINT64_C(0)) : f(UINT64_C(100));
    }

    /// TEST 9: Option wrapping a closure.
    std::optional<crane::fn<uint64_t(uint64_t)>> opt_adder(bool b) const {
      tree _self_val = *this;
      if (b) {
        return std::make_optional<crane::fn<uint64_t(uint64_t)>>(
            crane::fn<uint64_t(uint64_t)>([=, _self_val = std::move(_self_val)](
                uint64_t _x0) -> uint64_t {
              return _self_val.sum_values(_x0);
            }));
      }
      return std::optional<crane::fn<uint64_t(uint64_t)>>();
    }

    /// TEST 8: Match inside let-in where the partial application captures a
    /// match-bound field AND the match is inside a let continuation. Probes
    /// interaction between escape analysis and nested match.
    uint64_t extract_and_apply() const {
      if (std::holds_alternative<tree::Leaf>(this->v())) {
        return 0;
      } else {
        const auto &[l, v, r] = std::get<tree::Node>(this->v());
        crane::fn<uint64_t(uint64_t)> fl =
            [&](uint64_t _x0) -> uint64_t { return l->sum_values(_x0); };
        crane::fn<uint64_t(uint64_t)> fr =
            [&](uint64_t _x0) -> uint64_t { return r->sum_values(_x0); };
        return fl(v) + fr(v);
      }
    }

    /// TEST 6: Value type used twice in pair.
    std::pair<tree, tree> tree_pair() const {
      return std::make_pair(*this, *this);
    }

    /// TEST 5: Closure capturing a closure. The inner closure captures a tree,
    /// the outer captures the inner closure.
    uint64_t double_wrap(uint64_t x) const {
      crane::fn<uint64_t(uint64_t)> f =
          [&](uint64_t _x0) -> uint64_t { return this->sum_values(_x0); };
      return f(x) + x;
    }

    /// TEST 4: Partial application of a wrapper that stores its arg in a
    /// constructor.
    tree make_node(uint64_t v, const tree &r) const {
      return tree::node(crane::shared_child(this), v, r);
    }

    /// TEST 3: Compose two closures, each capturing a different tree.
    uint64_t compose_adders(const tree &t2, uint64_t x) const {
      return this->sum_values(t2.sum_values(x));
    }

    /// TEST 2: CPS-style: pass a continuation that captures value types.
    ///
    /// @tparam F0 callable for parameter @p k
    template <typename A, typename F0>
      requires std::is_invocable_r_v<A, F0 &, crane::fn<uint64_t(uint64_t)>>
    A with_tree(F0 &&k) const {
      tree _self_val = *this;
      return k([=, _self_val = std::move(_self_val)](uint64_t _x0) -> uint64_t {
        return _self_val.sum_values(_x0);
      });
    }

    /// TEST 1: Use value type in both a partial application AND as a
    /// constructor arg. Tests whether the move analysis correctly handles
    /// double-use.
    std::pair<tree, uint64_t> dup_tree() const {
      return std::make_pair(
          tree::node(crane::shared_child(this), UINT64_C(0), tree::leaf()),
          this->sum_values(UINT64_C(0)));
    }

    uint64_t sum_values(uint64_t x) const {
      if (std::holds_alternative<tree::Leaf>(this->v())) {
        return x;
      } else {
        const auto &[l, v, r] = std::get<tree::Node>(this->v());
        auto &&_sv0 = *l;
        if (std::holds_alternative<tree::Leaf>(_sv0.v())) {
          return v + x;
        } else {
          const auto &[_, lv, _] = std::get<tree::Node>(_sv0.v());
          auto &&_sv1 = *r;
          if (std::holds_alternative<tree::Leaf>(_sv1.v())) {
            return lv + x;
          } else {
            const auto &[_, rv, _] = std::get<tree::Node>(_sv1.v());
            return lv + rv + v + x;
          }
        }
      }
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

  template <typename A> struct mylist {
    // TYPES
    struct Mynil {};

    struct Mycons {
      A a0;
      std::shared_ptr<mylist<A>> a1;
    };

    using variant_t = std::variant<Mynil, Mycons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mylist() {}

    explicit mylist(Mynil _v) : v_(_v) {}

    explicit mylist(Mycons _v) : v_(std::move(_v)) {}

    static mylist<A> mynil() { return mylist<A>(Mynil{}); }

    static mylist<A> mycons(A a0, crane::shared_child_slot<mylist<A>> a1) {
      return mylist<A>(Mycons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~mylist() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<mylist<A>> {
        if (auto *_alt = std::get_if<Mycons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<mylist<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    mylist(const mylist &) = default;
    mylist &operator=(const mylist &) = default;
    mylist(mylist &&) = default;
    mylist &operator=(mylist &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    mylist<A> myrev() const { return this->myrev_append(mylist<A>::mynil()); }

    /// TEST 17: Build a list of closures, reverse it, and apply all. Probes
    /// whether closures survive list operations.
    mylist<A> myrev_append(mylist<A> acc) const {
      // Tail recursion as a loop.
      const mylist<A> *cur = this;
      mylist<A> cur_acc = std::move(acc);
      while (true) {
        auto &&_sv = *cur;
        if (std::holds_alternative<typename mylist<A>::Mynil>(_sv.v())) {
          return cur_acc;
        } else {
          const auto &[x, rest] = std::get<typename mylist<A>::Mycons>(_sv.v());
          cur = rest.get();
          cur_acc = mylist<A>::mycons(x, std::move(cur_acc));
        }
      }
    }

    uint64_t mylength() const {
      // Loop replaces the recursion; _pending counts the calls still to finish.
      std::size_t _pending = 0;
      const mylist<A> *cur = this;
      while (true) {
        auto &&_sv = *cur;
        if (std::holds_alternative<typename mylist<A>::Mynil>(_sv.v())) {
          uint64_t _result = 0;
          while (_pending != 0) {
            ++_result;
            --_pending;
          }
          return _result;
        } else {
          const auto &[_, rest] = std::get<typename mylist<A>::Mycons>(_sv.v());
          ++_pending;
          cur = rest.get();
        }
      }
    }

    template <typename T1, typename F1> T1 mylist_rec(T1 f, F1 &&f0) const {
      return this->template mylist_rect<T1>(std::move(f), f0);
    }

    template <typename T1, typename F1> T1 mylist_rect(T1 f, F1 &&f0) const {
      const mylist<A> *_self = this;

      // Explicit stack for the non-tail recursion of mylist_rect.
      struct _call {
        const mylist<A> *_self;
      };

      struct _after_mylist_rect {
        A y;
        std::shared_ptr<mylist<A>> m0;
      };

      using _frame = std::variant<_call, _after_mylist_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<typename mylist<A>::Mynil>(_sv.v())) {
            _result = f;
          } else {
            const auto &[y, m0] = std::get<typename mylist<A>::Mycons>(_sv.v());
            _stack.emplace_back(_after_mylist_rect{y, m0});
            _stack.emplace_back(_call{m0.get()});
          }
        } else {
          auto [y, m0] = std::move(std::get<_after_mylist_rect>(_popped));
          _stack.pop_back();
          _result = f0(y, *m0, std::move(_result));
        }
      }
      return _result;
    }
  };

  static inline const uint64_t test_dup_tree = []() {
    tree t = tree::node(tree::leaf(), UINT64_C(42), tree::leaf());
    std::pair<tree, uint64_t> p = t.dup_tree();
    return std::move(p.first).sum_values(UINT64_C(0)) + p.second;
  }();
  static inline const uint64_t test_cps = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                        UINT64_C(20),
                        tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
    return t.template with_tree<uint64_t>(
        [](const crane::fn<uint64_t(uint64_t)> &f) {
          return f(UINT64_C(5)) + f(UINT64_C(0));
        });
  }();
  static inline const uint64_t test_compose = []() {
    tree t1 = tree::node(tree::leaf(), UINT64_C(10), tree::leaf());
    tree t2 = tree::node(tree::leaf(), UINT64_C(20), tree::leaf());
    return t1.compose_adders(std::move(t2), UINT64_C(5));
  }();
  static inline const uint64_t test_partial_ctor = []() {
    return []() {
      tree t = tree::node(tree::leaf(), UINT64_C(42), tree::leaf());
      crane::fn<tree(uint64_t, tree)> f =
          [&](uint64_t _x0, tree _x1) -> tree { return t.make_node(_x0, _x1); };
      tree t2 = f(UINT64_C(99), tree::leaf());
      return t2.sum_values(UINT64_C(0));
    }();
  }();
  static inline const uint64_t test_double_wrap = []() {
    tree t = tree::node(tree::leaf(), UINT64_C(42), tree::leaf());
    return t.double_wrap(UINT64_C(10));
  }();
  static inline const uint64_t test_tree_pair = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                        UINT64_C(20),
                        tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
    std::pair<tree, tree> p = t.tree_pair();
    return std::move(p.first).sum_values(UINT64_C(0)) +
           std::move(p.second).sum_values(UINT64_C(0));
  }();
  /// TEST 7: Closure escaping through a list, then applied.
  static mylist<uint64_t>
  map_apply(const mylist<crane::fn<uint64_t(uint64_t)>> &fs, uint64_t x);
  static uint64_t mysum(const mylist<uint64_t> &l);
  static inline const uint64_t test_closure_escape_list = []() {
    return []() {
      tree t1 = tree::node(tree::leaf(), UINT64_C(10), tree::leaf());
      tree t2 = tree::node(tree::leaf(), UINT64_C(20), tree::leaf());
      mylist<crane::fn<uint64_t(uint64_t)>> fs =
          mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
              [=, t1 = std::move(t1)](uint64_t _x0) -> uint64_t {
                return t1.sum_values(_x0);
              },
              mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
                  [=, t2 = std::move(t2)](uint64_t _x0) -> uint64_t {
                    return t2.sum_values(_x0);
                  },
                  mylist<crane::fn<uint64_t(uint64_t)>>::mynil()));
      return mysum(map_apply(fs, 5));
    }();
  }();
  static inline const uint64_t test_extract_apply =
      tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                 UINT64_C(20),
                 tree::node(tree::leaf(), UINT64_C(30),
                            tree::leaf()))
          .extract_and_apply();
  static inline const uint64_t test_opt_closure = []() {
    tree t = tree::node(tree::leaf(), UINT64_C(42), tree::leaf());
    auto _cs = t.opt_adder(true);
    if (_cs.has_value()) {
      const crane::fn<uint64_t(uint64_t)> &f = *_cs;
      return f(UINT64_C(10));
    } else {
      return UINT64_C(0);
    }
  }();
  /// TEST 10: Two partial applications of the SAME function with DIFFERENT
  /// captured values. Both must independently own data.
  static inline const uint64_t test_two_partial = []() {
    return []() {
      tree t1 = tree::node(tree::leaf(), UINT64_C(10), tree::leaf());
      tree t2 = tree::node(tree::leaf(), UINT64_C(20), tree::leaf());
      crane::fn<uint64_t(uint64_t)> f =
          [&](uint64_t _x0) -> uint64_t { return t1.sum_values(_x0); };
      crane::fn<uint64_t(uint64_t)> g =
          [&](uint64_t _x0) -> uint64_t { return t2.sum_values(_x0); };
      return f(g(UINT64_C(0)));
    }();
  }();
  static inline const uint64_t test_branch_true =
      tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                 UINT64_C(20),
                 tree::node(tree::leaf(), UINT64_C(30),
                            tree::leaf()))
          .branch_use(true);
  /// f 0 = 60
  static inline const uint64_t test_branch_false =
      tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                 UINT64_C(20),
                 tree::node(tree::leaf(), UINT64_C(30),
                            tree::leaf()))
          .branch_use(false);
  /// With t = Node Leaf 42 Leaf: 43 + 44 = 87
  static inline const uint64_t test_clone_close =
      tree::node(tree::leaf(), UINT64_C(42), tree::leaf()).clone_and_close();
  /// TEST 13: Fold building tree from closures' results.
  static tree fold_tree_build(const mylist<crane::fn<uint64_t(uint64_t)>> &fs,
                              uint64_t acc);
  static inline const uint64_t test_fold_tree = []() {
    return []() {
      tree t1 = tree::node(tree::leaf(), UINT64_C(10), tree::leaf());
      tree t2 = tree::node(tree::leaf(), UINT64_C(20), tree::leaf());
      mylist<crane::fn<uint64_t(uint64_t)>> fs =
          mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
              [=, t1 = std::move(t1)](uint64_t _x0) -> uint64_t {
                return t1.sum_values(_x0);
              },
              mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
                  [=, t2 = std::move(t2)](uint64_t _x0) -> uint64_t {
                    return t2.sum_values(_x0);
                  },
                  mylist<crane::fn<uint64_t(uint64_t)>>::mynil()));
      tree result = fold_tree_build(fs, 5);
      return result.sum_values(UINT64_C(0));
    }();
  }();
  static inline const uint64_t test_pair_closure_tree = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                        UINT64_C(20),
                        tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
    std::pair<crane::fn<uint64_t(uint64_t)>, tree> p = t.pair_closure_tree();
    return p.first(UINT64_C(5)) + p.second.sum_values(UINT64_C(0));
  }();
  static inline const uint64_t test_chain =
      tree::node(tree::leaf(), UINT64_C(10), tree::leaf()).apply_chain(
          tree::node(tree::leaf(), UINT64_C(20), tree::leaf()),
          tree::node(tree::leaf(), UINT64_C(30), tree::leaf()), UINT64_C(5));
  static inline const uint64_t test_capture_branch =
      tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                 UINT64_C(20),
                 tree::node(tree::leaf(), UINT64_C(30),
                            tree::leaf()))
          .capture_in_branch(tree::leaf());
  static uint64_t apply_all(const mylist<crane::fn<uint64_t(uint64_t)>> &fs,
                            uint64_t x);
  static inline const uint64_t test_rev_closures = []() {
    return []() {
      tree t1 = tree::node(tree::leaf(), UINT64_C(10), tree::leaf());
      tree t2 = tree::node(tree::leaf(), UINT64_C(20), tree::leaf());
      tree t3 = tree::node(tree::leaf(), UINT64_C(30), tree::leaf());
      mylist<crane::fn<uint64_t(uint64_t)>> fs =
          mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
              [=, t1 = std::move(t1)](uint64_t _x0) -> uint64_t {
                return t1.sum_values(_x0);
              },
              mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
                  [=, t2 = std::move(t2)](uint64_t _x0) -> uint64_t {
                    return t2.sum_values(_x0);
                  },
                  mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
                      [=, t3 = std::move(t3)](uint64_t _x0) -> uint64_t {
                        return t3.sum_values(_x0);
                      },
                      mylist<crane::fn<uint64_t(uint64_t)>>::mynil())));
      mylist<crane::fn<uint64_t(uint64_t)>> rfs = fs.myrev();
      return apply_all(rfs, 5);
    }();
  }();
  static inline const uint64_t test_build_from_partial = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                        UINT64_C(20),
                        tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
    tree t2 = t.build_from_partial();
    return t2.sum_values(UINT64_C(0));
  }();
};
