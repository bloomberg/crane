#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct HofTreeLoopify {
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
  };

  template <typename A, typename P, typename F>
  static P tree_rect(P leaf0, F &&node0, const tree<A> &t) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const tree<A> *t;
    };

    struct _after_first_tree_rect {
      std::shared_ptr<tree<A>> t0;
      A a;
      const tree<A> *t1;
    };

    struct _after_second_tree_rect {
      std::shared_ptr<tree<A>> t0;
      A a;
      const tree<A> *t1;
      P tree_rect_result;
    };

    using _frame =
        std::variant<_call, _after_first_tree_rect, _after_second_tree_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&t});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const tree<A> &t = *std::get<_call>(_popped).t;
        _stack.pop_back();
        if (std::holds_alternative<typename tree<A>::Leaf>(t.v())) {
          _result = leaf0;
        } else {
          const auto &[t0, a, t1] = std::get<typename tree<A>::Node>(t.v());
          _stack.emplace_back(_after_first_tree_rect{t0, a, t1.get()});
          _stack.emplace_back(_call{t0.get()});
        }
      } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
        const tree<A> &t1 = *std::get<_after_first_tree_rect>(_popped).t1;
        auto [t0, a, _] = std::move(std::get<_after_first_tree_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(_after_second_tree_rect{std::move(t0), std::move(a),
                                                    &t1, std::move(_result)});
        _stack.emplace_back(_call{&t1});
      } else {
        const tree<A> &t1 = *std::get<_after_second_tree_rect>(_popped).t1;
        auto [t0, a, _, tree_rect_result] =
            std::move(std::get<_after_second_tree_rect>(_popped));
        _stack.pop_back();
        _result =
            node0(*t0, std::move(tree_rect_result), a, t1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename P, typename F>
  static P tree_rec(P leaf0, F &&node0, const tree<A> &t) {
    return tree_rect<A, P>(std::move(leaf0), node0, t);
  }

  static tree<uint64_t> depth_tree(uint64_t n);

  template <typename A, typename B, typename F>
    requires std::is_invocable_r_v<B, F &, A &>
  static tree<B> tree_map(F &&f, const tree<A> &t) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const tree<A> *t;
    };

    struct _after_first_tree_map {
      A x;
      const tree<A> *r;
    };

    struct _after_second_tree_map {
      A x;
      tree<B> tree_map_result;
    };

    using _frame =
        std::variant<_call, _after_first_tree_map, _after_second_tree_map>;
    tree<B> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&t});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const tree<A> &t = *std::get<_call>(_popped).t;
        _stack.pop_back();
        if (std::holds_alternative<typename tree<A>::Leaf>(t.v())) {
          _result = tree<B>::leaf();
        } else {
          const auto &[l, x, r] = std::get<typename tree<A>::Node>(t.v());
          _stack.emplace_back(_after_first_tree_map{x, r.get()});
          _stack.emplace_back(_call{l.get()});
        }
      } else if (std::holds_alternative<_after_first_tree_map>(_popped)) {
        const tree<A> &r = *std::get<_after_first_tree_map>(_popped).r;
        auto [x, _] = std::move(std::get<_after_first_tree_map>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_tree_map{std::move(x), std::move(_result)});
        _stack.emplace_back(_call{&r});
      } else {
        auto [x, tree_map_result] =
            std::move(std::get<_after_second_tree_map>(_popped));
        _stack.pop_back();
        _result =
            tree<B>::node(std::move(tree_map_result), f(x), std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename B, typename F>
    requires std::is_invocable_r_v<B, F &, B &&, A &, B &&>
  static B tree_fold(B base, F &&f, const tree<A> &t) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const tree<A> *t;
    };

    struct _after_first_tree_fold {
      A x;
      const tree<A> *r;
    };

    struct _after_second_tree_fold {
      A x;
      B tree_fold_result;
    };

    using _frame =
        std::variant<_call, _after_first_tree_fold, _after_second_tree_fold>;
    B _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&t});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const tree<A> &t = *std::get<_call>(_popped).t;
        _stack.pop_back();
        if (std::holds_alternative<typename tree<A>::Leaf>(t.v())) {
          _result = base;
        } else {
          const auto &[l, x, r] = std::get<typename tree<A>::Node>(t.v());
          _stack.emplace_back(_after_first_tree_fold{x, r.get()});
          _stack.emplace_back(_call{l.get()});
        }
      } else if (std::holds_alternative<_after_first_tree_fold>(_popped)) {
        const tree<A> &r = *std::get<_after_first_tree_fold>(_popped).r;
        auto [x, _] = std::move(std::get<_after_first_tree_fold>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_tree_fold{std::move(x), std::move(_result)});
        _stack.emplace_back(_call{&r});
      } else {
        auto [x, tree_fold_result] =
            std::move(std::get<_after_second_tree_fold>(_popped));
        _stack.pop_back();
        _result = f(std::move(tree_fold_result), x, std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename B, typename C, typename F>
    requires std::is_invocable_r_v<C, F &, A &, B &>
  static tree<C> tree_zip_with(F &&f, const tree<A> &t1, const tree<B> &t2) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const tree<B> *t2;
      const tree<A> *t1;
    };

    struct _after_first_tree_zip_with {
      A x1;
      const tree<A> *r1;
      B x2;
      const tree<B> *r2;
    };

    struct _after_second_tree_zip_with {
      A x1;
      B x2;
      tree<C> tree_zip_with_result;
    };

    using _frame = std::variant<_call, _after_first_tree_zip_with,
                                _after_second_tree_zip_with>;
    tree<C> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&t2, &t1});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const tree<B> &t2 = *std::get<_call>(_popped).t2;
        const tree<A> &t1 = *std::get<_call>(_popped).t1;
        _stack.pop_back();
        if (std::holds_alternative<typename tree<A>::Leaf>(t1.v())) {
          _result = tree<C>::leaf();
        } else {
          const auto &[l1, x1, r1] = std::get<typename tree<A>::Node>(t1.v());
          if (std::holds_alternative<typename tree<B>::Leaf>(t2.v())) {
            _result = tree<C>::leaf();
          } else {
            const auto &[l2, x2, r2] = std::get<typename tree<B>::Node>(t2.v());
            _stack.emplace_back(
                _after_first_tree_zip_with{x1, r1.get(), x2, r2.get()});
            _stack.emplace_back(_call{l2.get(), l1.get()});
          }
        }
      } else if (std::holds_alternative<_after_first_tree_zip_with>(_popped)) {
        const tree<A> &r1 = *std::get<_after_first_tree_zip_with>(_popped).r1;
        const tree<B> &r2 = *std::get<_after_first_tree_zip_with>(_popped).r2;
        auto [x1, _, x2, _] =
            std::move(std::get<_after_first_tree_zip_with>(_popped));
        _stack.pop_back();
        _stack.emplace_back(_after_second_tree_zip_with{
            std::move(x1), std::move(x2), std::move(_result)});
        _stack.emplace_back(_call{&r2, &r1});
      } else {
        auto [x1, x2, tree_zip_with_result] =
            std::move(std::get<_after_second_tree_zip_with>(_popped));
        _stack.pop_back();
        _result = tree<C>::node(std::move(tree_zip_with_result), f(x1, x2),
                                std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename B, typename S, typename F>
  static std::pair<S, tree<B>> tree_map_accum(F &&f, const S &acc,
                                              const tree<A> &t) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const tree<A> *t;
      S acc;
    };

    struct _after_first_tree_map_accum {
      A x;
      const tree<A> *r;
    };

    struct _after_second_tree_map_accum {
      tree<B> l_;
      B x_;
    };

    using _frame = std::variant<_call, _after_first_tree_map_accum,
                                _after_second_tree_map_accum>;
    std::pair<S, tree<B>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&t, acc});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const tree<A> &t = *std::get<_call>(_popped).t;
        auto [_, acc] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<typename tree<A>::Leaf>(t.v())) {
          _result = std::make_pair(std::move(acc), tree<B>::leaf());
        } else {
          const auto &[l, x, r] = std::get<typename tree<A>::Node>(t.v());
          _stack.emplace_back(_after_first_tree_map_accum{x, r.get()});
          _stack.emplace_back(_call{l.get(), std::move(acc)});
        }
      } else if (std::holds_alternative<_after_first_tree_map_accum>(_popped)) {
        const tree<A> &r = *std::get<_after_first_tree_map_accum>(_popped).r;
        auto [x, _] = std::move(std::get<_after_first_tree_map_accum>(_popped));
        _stack.pop_back();
        auto [acc1, l_] = std::move(_result);
        auto [acc2, x_] = f(std::move(acc1), x);
        _stack.emplace_back(
            _after_second_tree_map_accum{std::move(l_), std::move(x_)});
        _stack.emplace_back(_call{&r, std::move(acc2)});
      } else {
        auto [l_, x_] =
            std::move(std::get<_after_second_tree_map_accum>(_popped));
        _stack.pop_back();
        auto [acc3, r_] = std::move(_result);
        _result = std::make_pair(
            std::move(acc3),
            tree<B>::node(std::move(l_), std::move(x_), std::move(r_)));
      }
    }
    return _result;
  }

  static inline const tree<uint64_t> small_tree = tree<uint64_t>::node(
      tree<uint64_t>::node(tree<uint64_t>::node(tree<uint64_t>::leaf(), 1,
                                                tree<uint64_t>::leaf()),
                           2, tree<uint64_t>::node(tree<uint64_t>::leaf(), 3,
                                                   tree<uint64_t>::leaf())),
      4, tree<uint64_t>::node(tree<uint64_t>::node(tree<uint64_t>::leaf(), 5,
                                                   tree<uint64_t>::leaf()),
                              6, tree<uint64_t>::node(tree<uint64_t>::leaf(), 7,
                                                      tree<uint64_t>::leaf())));
  static inline const tree<uint64_t> mapped = tree_map<uint64_t, uint64_t>(
      [](uint64_t x) { return x * 2; },
      small_tree);
  static inline const uint64_t folded = tree_fold<uint64_t, uint64_t>(
      0,
      [](uint64_t l, uint64_t x, uint64_t r) { return l + x + r; },
      small_tree);
  static inline const tree<uint64_t> zipped =
      tree_zip_with<uint64_t, uint64_t, uint64_t>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          small_tree,
          small_tree);
  static inline const std::pair<uint64_t, tree<uint64_t>> accum =
      tree_map_accum<uint64_t, uint64_t, uint64_t>(
          [](uint64_t s, uint64_t x) { return std::make_pair(s + x, s); },
          0,
          small_tree);
  static inline const tree<uint64_t> deep = depth_tree(50000);
};
