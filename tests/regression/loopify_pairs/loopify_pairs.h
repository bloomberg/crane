#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

/// Consolidated UNIQUE pair/tuple operations.
struct LoopifyPairs {
  template <typename A> struct list {
    // TYPES
    struct Nil {};

    struct Cons {
      A a;
      std::shared_ptr<list<A>> l;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    list() {}

    explicit list(Nil _v) : v_(_v) {}

    explicit list(Cons _v) : v_(std::move(_v)) {}

    static list<A> nil() { return list<A>(Nil{}); }

    static list<A> cons(A a, crane::shared_child_slot<list<A>> l) {
      return list<A>(Cons{std::move(a), l.take()});
    }

    // MANIPULATORS
    ~list() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<list<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->l);
          }
        }
        return nullptr;
      };
      std::shared_ptr<list<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    list(const list &) = default;
    list &operator=(const list &) = default;
    list(list &&) = default;
    list &operator=(list &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F1>
  static P list_rect(P f, F1 &&f0, const list<A> &l) {
    // Explicit stack for the non-tail recursion of list_rect.
    struct _call {
      const list<A> *l;
    };

    struct _after_list_rect {
      A y;
      std::shared_ptr<list<A>> l0;
    };

    using _frame = std::variant<_call, _after_list_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<A> &l = *l_ptr;
        if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
          _result = f;
        } else {
          const auto &[y, l0] = std::get<typename list<A>::Cons>(l.v());
          _stack.emplace_back(_after_list_rect{y, l0});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [y, l0] = std::move(std::get<_after_list_rect>(_popped));
        _stack.pop_back();
        _result = f0(y, *l0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename P, typename F1>
  static P list_rec(P f, F1 &&f0, const list<A> &l) {
    return list_rect<A, P>(std::move(f), f0, l);
  }

  /// `partition p l` splits into (satisfies p, doesn't satisfy p).
  template <typename A, typename F0>
  static std::pair<list<A>, list<A>> partition(F0 &&p, const list<A> &l) {
    // Explicit stack for the non-tail recursion of partition.
    struct _call {
      const list<A> *l;
    };

    struct _after_partition {
      A x;
    };

    using _frame = std::variant<_call, _after_partition>;
    std::pair<list<A>, list<A>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<A> &l = *l_ptr;
        if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
          _result = std::make_pair(list<A>::nil(), list<A>::nil());
        } else {
          const auto &[x, xs] = std::get<typename list<A>::Cons>(l.v());
          _stack.emplace_back(_after_partition{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_partition>(_popped));
        _stack.pop_back();
        auto [yes, no] = std::move(_result);
        if (p(x)) {
          _result = std::make_pair(list<A>::cons(std::move(x), std::move(yes)),
                                   std::move(no));
        } else {
          _result = std::make_pair(std::move(yes),
                                   list<A>::cons(std::move(x), std::move(no)));
        }
      }
    }
    return _result;
  }

  /// `unzip l` splits list of nat pairs into pair of lists.
  static std::pair<list<uint64_t>, list<uint64_t>>
  unzip(const list<std::pair<uint64_t, uint64_t>> &l);

  /// LoopifyPairs::zip combines two lists into pairs.
  template <typename A, typename B>
  static list<std::pair<A, B>> zip(const list<A> &l1, const list<B> &l2) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<std::pair<A, B>>> _root{};
    std::shared_ptr<list<std::pair<A, B>>> *_write = nullptr;
    const list<B> *cur_l2 = &l2;
    const list<A> *cur_l1 = &l1;
    while (true) {
      if (std::holds_alternative<typename list<A>::Nil>(cur_l1->v())) {
        auto _value = list<std::pair<A, B>>::nil();
        (_write ? *(*_write = std::make_shared<list<std::pair<A, B>>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename list<A>::Cons>(cur_l1->v());
        if (std::holds_alternative<typename list<B>::Nil>(cur_l2->v())) {
          auto _value = list<std::pair<A, B>>::nil();
          (_write ? *(*_write = std::make_shared<list<std::pair<A, B>>>(
                          std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[y, ys] = std::get<typename list<B>::Cons>(cur_l2->v());
          auto _cell = typename list<std::pair<A, B>>::Cons(
              std::make_pair(x, y), nullptr);
          list<std::pair<A, B>> &_node = _write
              ? *(*_write =
                      std::make_shared<list<std::pair<A, B>>>(std::move(_cell)))
              : _root.emplace(std::move(_cell));
          _write =
              &std::get<typename list<std::pair<A, B>>::Cons>(_node.v_mut()).l;
          cur_l2 = ys.get();
          cur_l1 = xs.get();
          continue;
        }
      }
    }
    return std::move(*_root);
  }

  /// LoopifyPairs::zip3 combines three lists.
  template <typename A, typename B, typename C>
  static list<std::pair<A, std::pair<B, C>>>
  zip3(const list<A> &l1, const list<B> &l2, const list<C> &l3) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<std::pair<A, std::pair<B, C>>>> _root{};
    std::shared_ptr<list<std::pair<A, std::pair<B, C>>>> *_write = nullptr;
    const list<C> *cur_l3 = &l3;
    const list<B> *cur_l2 = &l2;
    const list<A> *cur_l1 = &l1;
    while (true) {
      if (std::holds_alternative<typename list<A>::Nil>(cur_l1->v())) {
        auto _value = list<std::pair<A, std::pair<B, C>>>::nil();
        (_write ? *(*_write =
                        std::make_shared<list<std::pair<A, std::pair<B, C>>>>(
                            std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename list<A>::Cons>(cur_l1->v());
        if (std::holds_alternative<typename list<B>::Nil>(cur_l2->v())) {
          auto _value = list<std::pair<A, std::pair<B, C>>>::nil();
          (_write ? *(*_write =
                          std::make_shared<list<std::pair<A, std::pair<B, C>>>>(
                              std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[y, ys] = std::get<typename list<B>::Cons>(cur_l2->v());
          if (std::holds_alternative<typename list<C>::Nil>(cur_l3->v())) {
            auto _value = list<std::pair<A, std::pair<B, C>>>::nil();
            (_write ? *(*_write = std::make_shared<
                            list<std::pair<A, std::pair<B, C>>>>(
                            std::move(_value)))
                    : _root.emplace(std::move(_value)));
            break;
          } else {
            const auto &[z, zs] = std::get<typename list<C>::Cons>(cur_l3->v());
            auto _cell = typename list<std::pair<A, std::pair<B, C>>>::Cons(
                std::make_pair(x, std::make_pair(y, z)), nullptr);
            list<std::pair<A, std::pair<B, C>>> &_node = _write
                ? *(*_write =
                        std::make_shared<list<std::pair<A, std::pair<B, C>>>>(
                            std::move(_cell)))
                : _root.emplace(std::move(_cell));
            _write =
                &std::get<typename list<std::pair<A, std::pair<B, C>>>::Cons>(
                    _node.v_mut())
                    .l;
            cur_l3 = zs.get();
            cur_l2 = ys.get();
            cur_l1 = xs.get();
            continue;
          }
        }
      }
    }
    return std::move(*_root);
  }

  /// `split_at n l` splits at position n.
  template <typename A>
  static std::pair<list<A>, list<A>> split_at(uint64_t n, const list<A> &l) {
    // Explicit stack for the non-tail recursion of split_at.
    struct _call {
      const list<A> *l;
      uint64_t n;
    };

    struct _after_split_at {
      A x;
    };

    using _frame = std::variant<_call, _after_split_at>;
    std::pair<list<A>, list<A>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l, n});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr, n] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<A> &l = *l_ptr;
        if (n == 0) {
          _result = std::make_pair(list<A>::nil(), l);
        } else {
          uint64_t m = n - 1;
          if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
            _result = std::make_pair(list<A>::nil(), list<A>::nil());
          } else {
            const auto &[x, xs] = std::get<typename list<A>::Cons>(l.v());
            _stack.emplace_back(_after_split_at{x});
            _stack.emplace_back(_call{xs.get(), m});
          }
        }
      } else {
        auto [x] = std::move(std::get<_after_split_at>(_popped));
        _stack.pop_back();
        auto [taken, rest] = std::move(_result);
        _result = std::make_pair(list<A>::cons(std::move(x), std::move(taken)),
                                 std::move(rest));
      }
    }
    return _result;
  }

  /// LoopifyPairs::swizzle separates into even/odd positions.
  template <typename A>
  static std::pair<list<A>, list<A>> swizzle(const list<A> &l) {
    // Explicit stack for the non-tail recursion of swizzle.
    struct _call {
      const list<A> *l;
    };

    struct _after_swizzle {
      A x;
      A y;
    };

    using _frame = std::variant<_call, _after_swizzle>;
    std::pair<list<A>, list<A>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<A> &l = *l_ptr;
        if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
          _result = std::make_pair(list<A>::nil(), list<A>::nil());
        } else {
          const auto &[x, l0] = std::get<typename list<A>::Cons>(l.v());
          auto &&_sv0 = *l0;
          if (std::holds_alternative<typename list<A>::Nil>(_sv0.v())) {
            _result = std::make_pair(list<A>::cons(x, list<A>::nil()),
                                     list<A>::nil());
          } else {
            const auto &[y, rest] = std::get<typename list<A>::Cons>(_sv0.v());
            _stack.emplace_back(_after_swizzle{x, y});
            _stack.emplace_back(_call{rest.get()});
          }
        }
      } else {
        auto [x, y] = std::move(std::get<_after_swizzle>(_popped));
        _stack.pop_back();
        auto [evens, odds] = std::move(_result);
        _result = std::make_pair(list<A>::cons(std::move(x), std::move(evens)),
                                 list<A>::cons(std::move(y), std::move(odds)));
      }
    }
    return _result;
  }

  /// `span p l` splits at first element not satisfying p.
  template <typename A, typename F0>
  static std::pair<list<A>, list<A>> span(F0 &&p, const list<A> &l) {
    // Explicit stack for the non-tail recursion of span.
    struct _call {
      const list<A> *l;
    };

    struct _after_span {
      A x;
    };

    using _frame = std::variant<_call, _after_span>;
    std::pair<list<A>, list<A>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<A> &l = *l_ptr;
        if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
          _result = std::make_pair(list<A>::nil(), list<A>::nil());
        } else {
          const auto &[x, xs] = std::get<typename list<A>::Cons>(l.v());
          if (p(x)) {
            _stack.emplace_back(_after_span{x});
            _stack.emplace_back(_call{xs.get()});
          } else {
            _result = std::make_pair(list<A>::nil(),
                                     list<A>::cons(x, crane::shared_child(xs)));
          }
        }
      } else {
        auto [x] = std::move(std::get<_after_span>(_popped));
        _stack.pop_back();
        auto [ys, zs] = std::move(_result);
        _result = std::make_pair(list<A>::cons(std::move(x), std::move(ys)),
                                 std::move(zs));
      }
    }
    return _result;
  }

  /// `partition3 pivot l` three-way partition around pivot.
  static std::pair<list<uint64_t>, std::pair<list<uint64_t>, list<uint64_t>>>
  partition3(uint64_t pivot, const list<uint64_t> &l);
  /// `min_max l` finds both min and max in one pass.
  static std::pair<uint64_t, uint64_t> min_max(const list<uint64_t> &l);
  /// LoopifyPairs::sum_and_count computes both in one pass.
  static std::pair<uint64_t, uint64_t> sum_and_count(const list<uint64_t> &l);
  /// LoopifyPairs::sum_prod_count triple accumulator.
  static std::pair<uint64_t, std::pair<uint64_t, uint64_t>>
  sum_prod_count(const list<uint64_t> &l);

  /// `mapAccumL f acc l` map with accumulator threading.
  template <typename F0>
  static std::pair<uint64_t, list<uint64_t>>
  mapAccumL(F0 &&f, uint64_t acc, const list<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of mapAccumL.
    struct _call {
      const list<uint64_t> *l;
      uint64_t acc;
    };

    struct _after_mapAccumL {
      uint64_t y;
    };

    using _frame = std::variant<_call, _after_mapAccumL>;
    std::pair<uint64_t, list<uint64_t>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l, acc});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr, acc] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<list<uint64_t>::Nil>(l.v())) {
          _result = std::make_pair(acc, list<uint64_t>::nil());
        } else {
          const auto &[x, xs] = std::get<list<uint64_t>::Cons>(l.v());
          auto [acc_, y] = f(acc, x);
          _stack.emplace_back(_after_mapAccumL{y});
          _stack.emplace_back(_call{xs.get(), acc_});
        }
      } else {
        auto [y] = std::move(std::get<_after_mapAccumL>(_popped));
        _stack.pop_back();
        auto [final_acc, ys] = std::move(_result);
        _result =
            std::make_pair(final_acc, list<uint64_t>::cons(y, std::move(ys)));
      }
    }
    return _result;
  }

  /// `lookup_all key l` finds all values associated with key.
  static list<uint64_t>
  lookup_all(uint64_t key, const list<std::pair<uint64_t, uint64_t>> &l);
  /// `swap_pairs l` swaps elements in each pair.
  static list<std::pair<uint64_t, uint64_t>>
  swap_pairs(const list<std::pair<uint64_t, uint64_t>> &l);
};
