#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

/// Complex control flow and pattern matching edge cases.
struct LoopifyPatterns {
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

  /// `multi_let n` multiple sequential let bindings before recursion.
  static uint64_t multi_let(uint64_t n);
  /// `nested_if n` deeply nested if-then-else with recursion at different
  /// depths.
  static uint64_t nested_if_fuel(uint64_t fuel, uint64_t n);
  static uint64_t nested_if(uint64_t n);
  /// `deep_nest n` deeply nested function application.
  static uint64_t deep_nest(uint64_t n);
  /// `bool_chain n target` multiple recursive calls in || chain.
  static bool bool_chain_fuel(uint64_t fuel, uint64_t n, uint64_t target);
  static bool bool_chain(uint64_t n, uint64_t target);
  /// `chained_comp n` boolean result with double recursion.
  static bool chained_comp(uint64_t n);
  /// `tuple_constr n` recursive calls in multiple tuple positions.
  static std::pair<std::pair<uint64_t, uint64_t>, uint64_t>
  tuple_constr(uint64_t n);
  /// `sum_prod_count l a_sum a_prod a_count` multiple accumulator updates.
  static std::pair<std::pair<uint64_t, uint64_t>, uint64_t>
  sum_prod_count(const list<uint64_t> &l, uint64_t a_sum, uint64_t a_prod,
                 uint64_t a_count);
  /// `split_by_sign l pos neg` partition with dual accumulators.
  static std::pair<list<uint64_t>, list<uint64_t>>
  split_by_sign_aux(const list<uint64_t> &l, uint64_t base,
                    const list<uint64_t> &pos, const list<uint64_t> &neg);
  static std::pair<list<uint64_t>, list<uint64_t>>
  split_by_sign(const list<uint64_t> &l, uint64_t base);
  /// `guard_accum acc l` multiple when-style guards with different logic.
  static uint64_t guard_accum(uint64_t acc, const list<uint64_t> &l);
  /// `cons_computed n l` cons with conditional parameter change.
  static list<uint64_t> cons_computed(uint64_t n, const list<uint64_t> &l);
  /// `mod_pattern n` recursive call in mod expression.
  static uint64_t mod_pattern(uint64_t n);
  /// `alternating_ops n` alternating operations based on modulo.
  static uint64_t alternating_ops(uint64_t n);

  /// `max_by f l` recursive max with function application.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, const uint64_t &> &&
             std::is_invocable_r_v<uint64_t, F0 &, uint64_t &>
  static uint64_t max_by(F0 &&f, const list<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of max_by.
    struct _call {
      const list<uint64_t> *l;
    };

    struct _after_max_by {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_max_by>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<list<uint64_t>::Nil>(l.v())) {
          _result = 0;
        } else {
          const auto &[x, xs] = std::get<list<uint64_t>::Cons>(l.v());
          auto &&_sv = *xs;
          if (std::holds_alternative<list<uint64_t>::Nil>(_sv.v())) {
            _result = f(x);
          } else {
            _stack.emplace_back(_after_max_by{x});
            _stack.emplace_back(_call{xs.get()});
          }
        }
      } else {
        auto [x] = std::move(std::get<_after_max_by>(_popped));
        _stack.pop_back();
        uint64_t rest_max = _result;
        uint64_t fx = f(x);
        if (fx < rest_max) {
          _result = rest_max;
        } else {
          _result = fx;
        }
      }
    }
    return _result;
  }

  /// `replace_at idx value l` replace element at index.
  static list<uint64_t> replace_at(uint64_t idx, uint64_t value,
                                   const list<uint64_t> &l);
  /// `nested_pattern l` three-element tuple pattern.
  static uint64_t nested_pattern(
      const list<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>> &l);
  /// `let_nested n` let with nested let in binding.
  static uint64_t let_nested(uint64_t n);

  /// `insert_everywhere x l` insert element at all possible positions.
  template <typename A>
  static list<list<A>> insert_everywhere(const A &x, const list<A> &l) {
    // Explicit stack for the non-tail recursion of insert_everywhere.
    struct _call {
      const list<A> *l;
    };

    struct _after_insert_everywhere {
      A h;
      std::shared_ptr<list<A>> t;
      crane::fn<list<list<A>>(list<list<A>>)> map_cons_h;
    };

    using _frame = std::variant<_call, _after_insert_everywhere>;
    list<list<A>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<A> &l = *l_ptr;
        if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
          _result = list<list<A>>::cons(list<A>::cons(x, list<A>::nil()),
                                        list<list<A>>::nil());
        } else {
          const auto &[h, t] = std::get<typename list<A>::Cons>(l.v());
          const list<A> &t_value = *t;
          auto map_cons_h = [=, h = h](list<list<A>> lsts) -> list<list<A>> {
            // Explicit stack for the non-tail recursion of map_cons_h.
            struct _call {
              list<list<A>> lsts;
            };

            struct _after_map_cons_h {
              list<A> lst;
            };

            using _frame = std::variant<_call, _after_map_cons_h>;
            list<list<A>> _result{};
            crane::small_vector<_frame> _stack;
            _stack.emplace_back(_call{std::move(lsts)});
            while (!_stack.empty()) {
              _frame &_popped = _stack.back();
              if (std::holds_alternative<_call>(_popped)) {
                auto [lsts] = std::move(std::get<_call>(_popped));
                _stack.pop_back();
                if (std::holds_alternative<typename list<list<A>>::Nil>(
                        lsts.v_mut())) {
                  _result = list<list<A>>::nil();
                } else {
                  auto &[lst, rest] =
                      std::get<typename list<list<A>>::Cons>(lsts.v_mut());
                  _stack.emplace_back(_after_map_cons_h{std::move(lst)});
                  _stack.emplace_back(_call{*rest});
                }
              } else {
                auto [lst] = std::move(std::get<_after_map_cons_h>(_popped));
                _stack.pop_back();
                _result = list<list<A>>::cons(list<A>::cons(h, std::move(lst)),
                                              std::move(_result));
              }
            }
            return _result;
          };
          _stack.emplace_back(
              _after_insert_everywhere{h, t, std::move(map_cons_h)});
          _stack.emplace_back(_call{t.get()});
        }
      } else {
        auto [h, t, map_cons_h] =
            std::move(std::get<_after_insert_everywhere>(_popped));
        _stack.pop_back();
        const list<A> &t_value = *t;
        _result =
            list<list<A>>::cons(list<A>::cons(x, list<A>::cons(h, t_value)),
                                map_cons_h(std::move(_result)));
      }
    }
    return _result;
  }

  /// Helper: list length.
  static uint64_t list_len(const list<uint64_t> &l);

  /// `merge_by cmp l1 l2` merge with custom comparator.
  template <typename F1>
  static list<uint64_t> merge_by_fuel(uint64_t fuel, F1 &&cmp,
                                      const list<uint64_t> &l1,
                                      const list<uint64_t> &l2) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<uint64_t>> _root{};
    std::shared_ptr<list<uint64_t>> *_write = nullptr;
    const list<uint64_t> *cur_l2 = &l2;
    const list<uint64_t> *cur_l1 = &l1;
    while (true) {
      if (fuel == 0) {
        auto _value = *cur_l1;
        (_write ? *(*_write =
                        std::make_shared<list<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      uint64_t f = fuel - 1;
      if (std::holds_alternative<list<uint64_t>::Nil>(cur_l1->v())) {
        auto _value = *cur_l2;
        (_write ? *(*_write =
                        std::make_shared<list<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<list<uint64_t>::Cons>(cur_l1->v());
        if (std::holds_alternative<list<uint64_t>::Nil>(cur_l2->v())) {
          auto _value = *cur_l1;
          (_write ? *(*_write =
                          std::make_shared<list<uint64_t>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[y, ys] = std::get<list<uint64_t>::Cons>(cur_l2->v());
          if (cmp(x, y) <= 0) {
            auto _cell = list<uint64_t>::Cons(x, nullptr);
            list<uint64_t> &_node =
                _write ? *(*_write = std::make_shared<list<uint64_t>>(
                               std::move(_cell)))
                       : _root.emplace(std::move(_cell));
            _write = &std::get<list<uint64_t>::Cons>(_node.v_mut()).l;
            cur_l2 = &*cur_l2;
            cur_l1 = xs.get();
            fuel = f;
            continue;
          } else {
            auto _cell = list<uint64_t>::Cons(y, nullptr);
            list<uint64_t> &_node =
                _write ? *(*_write = std::make_shared<list<uint64_t>>(
                               std::move(_cell)))
                       : _root.emplace(std::move(_cell));
            _write = &std::get<list<uint64_t>::Cons>(_node.v_mut()).l;
            cur_l2 = ys.get();
            cur_l1 = &*cur_l1;
            fuel = f;
            continue;
          }
        }
      }
    }
    return std::move(*_root);
  }

  template <typename F0>
  static list<uint64_t> merge_by(F0 &&cmp, const list<uint64_t> &l1,
                                 const list<uint64_t> &l2) {
    return merge_by_fuel(list_len(l1) + list_len(l2), cmp, l1, l2);
  }

  /// `process_twice l` applies recursion twice: process(process(xs)).
  static list<uint64_t> process_twice_fuel(uint64_t fuel,
                                           const list<uint64_t> &l);
  static list<uint64_t> process_twice(const list<uint64_t> &l);
  /// `as_guard l` uses as-pattern with guard (length check).
  static list<uint64_t> as_guard_fuel(uint64_t fuel, const list<uint64_t> &l);
  static list<uint64_t> as_guard(const list<uint64_t> &l);
  /// `quad_sum_pattern l` pattern with 4-way split.
  static uint64_t quad_sum_pattern(const list<uint64_t> &l);
  /// `multi_guard l` demonstrates pattern with multiple conditional branches.
  static uint64_t multi_guard(const list<uint64_t> &l);
  /// Internal helper for double_append.
  static list<uint64_t> append_lists(const list<uint64_t> &l1,
                                     list<uint64_t> l2);
  /// `double_append l1 l2` uses recursive result twice: h :: (rest \@ rest).
  static list<uint64_t> double_append(const list<uint64_t> &l1,
                                      list<uint64_t> l2);
  /// `process_twice_alt l` applies transformation twice on recursive result.
  static list<uint64_t> process_twice_alt_fuel(uint64_t fuel,
                                               const list<uint64_t> &l);
  static list<uint64_t> process_twice_alt(const list<uint64_t> &l);
  /// `sum_if_positive_else_double l` conditional logic on each element.
  static uint64_t sum_if_positive_else_double(const list<uint64_t> &l);

  /// `take_until p l` takes elements until predicate is true.
  template <typename F0>
  static list<uint64_t> take_until(F0 &&p, const list<uint64_t> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<uint64_t>> _root{};
    std::shared_ptr<list<uint64_t>> *_write = nullptr;
    const list<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<list<uint64_t>::Nil>(cur_l->v())) {
        auto _value = list<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<list<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<list<uint64_t>::Cons>(cur_l->v());
        if (p(x)) {
          auto _value = list<uint64_t>::nil();
          (_write ? *(*_write =
                          std::make_shared<list<uint64_t>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        }
        auto _cell = list<uint64_t>::Cons(x, nullptr);
        list<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<list<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<list<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  /// `partition_by p q l` partitions into 3 categories based on two predicates.
  template <typename F0, typename F1>
  static std::pair<std::pair<list<uint64_t>, list<uint64_t>>, list<uint64_t>>
  partition_by(F0 &&p, F1 &&q, const list<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of partition_by.
    struct _call {
      const list<uint64_t> *l;
    };

    struct _after_partition_by {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_partition_by>;
    std::pair<std::pair<list<uint64_t>, list<uint64_t>>,
              list<uint64_t>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<list<uint64_t>::Nil>(l.v())) {
          _result = std::make_pair(
              std::make_pair(list<uint64_t>::nil(), list<uint64_t>::nil()),
              list<uint64_t>::nil());
        } else {
          const auto &[x, xs] = std::get<list<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_partition_by{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_partition_by>(_popped));
        _stack.pop_back();
        auto [p0, cs] = std::move(_result);
        auto [as_, bs] = std::move(p0);
        if (p(x)) {
          _result = std::make_pair(
              std::make_pair(list<uint64_t>::cons(x, std::move(as_)),
                             std::move(bs)),
              std::move(cs));
        } else if (q(x)) {
          _result = std::make_pair(
              std::make_pair(std::move(as_),
                             list<uint64_t>::cons(x, std::move(bs))),
              std::move(cs));
        } else {
          _result =
              std::make_pair(std::make_pair(std::move(as_), std::move(bs)),
                             list<uint64_t>::cons(x, std::move(cs)));
        }
      }
    }
    return _result;
  }

  /// `merge_alternating l1 l2` merges two lists by alternating elements.
  static list<uint64_t> merge_alternating(const list<uint64_t> &l1,
                                          const list<uint64_t> &l2);

  /// `filter_map_indexed p f l` filters and maps with index.
  template <typename F0, typename F1>
  static list<uint64_t>
  filter_map_indexed_aux(F0 &&p, F1 &&f, const list<uint64_t> &l,
                         uint64_t idx) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<uint64_t>> _root{};
    std::shared_ptr<list<uint64_t>> *_write = nullptr;
    const list<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<list<uint64_t>::Nil>(cur_l->v())) {
        auto _value = list<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<list<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<list<uint64_t>::Cons>(cur_l->v());
        if (p(idx, x)) {
          auto _cell = list<uint64_t>::Cons(f(x), nullptr);
          list<uint64_t> &_node =
              _write ? *(*_write =
                             std::make_shared<list<uint64_t>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<list<uint64_t>::Cons>(_node.v_mut()).l;
          ++idx;
          cur_l = xs.get();
          continue;
        }
        ++idx;
        cur_l = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  template <typename F0, typename F1>
  static list<uint64_t> filter_map_indexed(F0 &&p, F1 &&f,
                                           const list<uint64_t> &l) {
    return filter_map_indexed_aux(p, f, l, 0);
  }

  /// `four_elem l` four-element destructuring pattern with fallback cases.
  static uint64_t four_elem(const list<uint64_t> &l);
};
