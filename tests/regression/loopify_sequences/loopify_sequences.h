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

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }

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

struct LoopifySequences {
  /// `alternate_sum sign acc l` alternating sum with sign flip.
  static uint64_t alternate_sum(uint64_t sign, uint64_t acc,
                                const List<uint64_t> &l);

  /// `intercalate sep lists` inserts sep between lists and flattens.
  template <typename A>
  static List<A> intercalate(const List<A> &sep, const List<List<A>> &lists) {
    // Explicit stack for the non-tail recursion of intercalate.
    struct _call {
      const List<List<A>> *lists;
    };

    struct _after_intercalate {
      List<A> l;
    };

    using _frame = std::variant<_call, _after_intercalate>;
    List<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&lists});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [lists_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<List<A>> &lists = *lists_ptr;
        if (std::holds_alternative<typename List<List<A>>::Nil>(lists.v())) {
          _result = List<A>::nil();
        } else {
          const auto &[l, rest] =
              std::get<typename List<List<A>>::Cons>(lists.v());
          auto &&_sv = *rest;
          if (std::holds_alternative<typename List<List<A>>::Nil>(_sv.v())) {
            _result = std::move(l);
          } else {
            _stack.emplace_back(_after_intercalate{l});
            _stack.emplace_back(_call{rest.get()});
          }
        }
      } else {
        auto [l] = std::move(std::get<_after_intercalate>(_popped));
        _stack.pop_back();
        _result = l.app(sep.app(std::move(_result)));
      }
    }
    return _result;
  }

  /// `join_with sep l` joins list elements with separator.
  template <typename A> static List<A> join_with(A sep, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return List<A>::nil();
    } else {
      const auto &[x, xs] = std::get<typename List<A>::Cons>(l.v());
      auto go = [&](const List<A> &rest) -> List<A> {
        // Explicit stack for the non-tail recursion of go.
        struct _call {
          const List<A> *rest;
        };

        struct _after_go {
          A y;
        };

        using _frame = std::variant<_call, _after_go>;
        List<A> _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{&rest});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            auto [rest_ptr] = std::move(std::get<_call>(_popped));
            _stack.pop_back();
            const List<A> &rest = *rest_ptr;
            if (std::holds_alternative<typename List<A>::Nil>(rest.v())) {
              _result = List<A>::nil();
            } else {
              const auto &[y, ys] = std::get<typename List<A>::Cons>(rest.v());
              _stack.emplace_back(_after_go{y});
              _stack.emplace_back(_call{ys.get()});
            }
          } else {
            auto [y] = std::move(std::get<_after_go>(_popped));
            _stack.pop_back();
            _result = List<A>::cons(
                sep, List<A>::cons(std::move(y), std::move(_result)));
          }
        }
        return _result;
      };
      return List<A>::cons(x, go(*xs));
    }
  }

  /// `transpose l` transposes a list of lists.
  template <typename A>
  static List<List<A>> transpose_fuel(uint64_t fuel, const List<List<A>> &ll) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<List<A>>> _root{};
    std::shared_ptr<List<List<A>>> *_write = nullptr;
    List<List<A>> cur_ll = ll;
    while (true) {
      if (fuel == 0) {
        auto _value = List<List<A>>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<List<A>>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      uint64_t f = fuel - 1;
      auto all_nil = [](const List<List<A>> &l) -> bool {
        // Tail recursion as a loop.
        const List<List<A>> *cur_l = &l;
        while (true) {
          if (std::holds_alternative<typename List<List<A>>::Nil>(cur_l->v())) {
            return true;
          } else {
            const auto &[xs, xss] =
                std::get<typename List<List<A>>::Cons>(cur_l->v());
            if (std::holds_alternative<typename List<A>::Nil>(xs.v())) {
              cur_l = xss.get();
            } else {
              return false;
            }
          }
        }
      };
      if (all_nil(cur_ll)) {
        auto _value = List<List<A>>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<List<A>>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      auto heads = [&](const List<List<A>> &l) -> List<A> {
        // Explicit stack for the non-tail recursion of heads.
        struct _call {
          const List<List<A>> *l;
        };

        struct _after_heads {
          A y;
        };

        using _frame = std::variant<_call, _after_heads>;
        List<A> _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{&l});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            auto [l_ptr] = std::move(std::get<_call>(_popped));
            _stack.pop_back();
            const List<List<A>> &l = *l_ptr;
            if (std::holds_alternative<typename List<List<A>>::Nil>(l.v())) {
              _result = List<A>::nil();
            } else {
              const auto &[xs, xss] =
                  std::get<typename List<List<A>>::Cons>(l.v());
              if (std::holds_alternative<typename List<A>::Nil>(xs.v())) {
                _stack.emplace_back(_call{xss.get()});
              } else {
                const auto &[y, _] = std::get<typename List<A>::Cons>(xs.v());
                _stack.emplace_back(_after_heads{y});
                _stack.emplace_back(_call{xss.get()});
              }
            }
          } else {
            auto [y] = std::move(std::get<_after_heads>(_popped));
            _stack.pop_back();
            _result = List<A>::cons(std::move(y), std::move(_result));
          }
        }
        return _result;
      };
      auto tails = [&](const List<List<A>> &l) -> List<List<A>> {
        // Explicit stack for the non-tail recursion of tails.
        struct _call {
          const List<List<A>> *l;
        };

        struct _after_tails {
          std::shared_ptr<List<A>> ys;
        };

        using _frame = std::variant<_call, _after_tails>;
        List<List<A>> _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{&l});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            auto [l_ptr] = std::move(std::get<_call>(_popped));
            _stack.pop_back();
            const List<List<A>> &l = *l_ptr;
            if (std::holds_alternative<typename List<List<A>>::Nil>(l.v())) {
              _result = List<List<A>>::nil();
            } else {
              const auto &[xs, xss] =
                  std::get<typename List<List<A>>::Cons>(l.v());
              if (std::holds_alternative<typename List<A>::Nil>(xs.v())) {
                _stack.emplace_back(_call{xss.get()});
              } else {
                const auto &[_, ys] = std::get<typename List<A>::Cons>(xs.v());
                _stack.emplace_back(_after_tails{ys});
                _stack.emplace_back(_call{xss.get()});
              }
            }
          } else {
            auto [ys] = std::move(std::get<_after_tails>(_popped));
            _stack.pop_back();
            _result = List<List<A>>::cons(*ys, std::move(_result));
          }
        }
        return _result;
      };
      auto _cell = typename List<List<A>>::Cons(heads(cur_ll), nullptr);
      List<List<A>> &_node =
          _write ? *(*_write =
                         std::make_shared<List<List<A>>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<List<A>>::Cons>(_node.v_mut()).l;
      cur_ll = tails(cur_ll);
      fuel = f;
      continue;
    }
    return std::move(*_root);
  }

  template <typename A>
  static List<List<A>> transpose(const List<List<A>> &ll) {
    return transpose_fuel<A>(100, ll);
  }

  /// `collatz_list n` generates collatz sequence.
  static List<uint64_t> collatz_list_fuel(uint64_t fuel, uint64_t n);
  static List<uint64_t> collatz_list(uint64_t n);
  /// `run_sum l` running sum (scanl for addition).
  static List<uint64_t> run_sum_aux(uint64_t acc, const List<uint64_t> &l);
  static List<uint64_t> run_sum(const List<uint64_t> &l);
  /// `rotate_left n l` rotates list left by n positions.
  static List<uint64_t> rotate_left_fuel(uint64_t fuel, uint64_t n,
                                         const List<uint64_t> &l);
  static List<uint64_t> rotate_left(uint64_t n, const List<uint64_t> &l);

  /// `iterate f n x` generates `x, f x, f (f x), ...` of length n.
  template <typename F0>
  static List<uint64_t> iterate(F0 &&f, uint64_t n, uint64_t x) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<uint64_t>> _root{};
    std::shared_ptr<List<uint64_t>> *_write = nullptr;
    while (n != 0) {
      auto _cell = List<uint64_t>::Cons(x, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      x = f(x);
      --n;
      continue;
    }
    auto _value = List<uint64_t>::nil();
    (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  /// `sum_acc acc l` sum with accumulator.
  static uint64_t sum_acc(uint64_t acc, const List<uint64_t> &l);
  /// `repeat_string s n` repeats string n times (using list as string).
  static List<uint64_t> repeat_string(const List<uint64_t> &s, uint64_t n);
  /// `repeat_with_sep s sep n` repeats with separator.
  static List<uint64_t> repeat_with_sep(List<uint64_t> s,
                                        const List<uint64_t> &sep, uint64_t n);
  /// `string_chain s n` recursive string chain: s-chain(s, n-1)-end.
  static List<uint64_t>
  string_chain_fuel(uint64_t fuel, const List<uint64_t> &s, uint64_t n,
                    const List<uint64_t> &sep, List<uint64_t> end_marker);
  static List<uint64_t> string_chain(const List<uint64_t> &s, uint64_t n,
                                     const List<uint64_t> &sep,
                                     List<uint64_t> end_marker);
  /// `split_by_sign l base pos neg` splits list based on base threshold.
  static std::pair<List<uint64_t>, List<uint64_t>>
  split_by_sign(const List<uint64_t> &l, uint64_t base,
                const List<uint64_t> &pos, const List<uint64_t> &neg);
  /// `differences l` computes differences between consecutive elements.
  static List<uint64_t> differences(const List<uint64_t> &l);
  /// `replace_at idx value l` replaces element at index with value.
  static List<uint64_t> replace_at(uint64_t idx, uint64_t value,
                                   const List<uint64_t> &l);
  /// `cycle n l` repeats list n times.
  static List<uint64_t> cycle(uint64_t n, const List<uint64_t> &l);
  /// Helper: get first element.
  static uint64_t first_elem(const List<uint64_t> &l);
  /// Helper: get last element.
  static uint64_t last_elem(const List<uint64_t> &l);
  /// Helper: remove first element.
  static List<uint64_t> tail_list(const List<uint64_t> &l);
  /// Helper: remove last element.
  static List<uint64_t> init_list(const List<uint64_t> &l);
  /// `is_palindrome s` checks if list is a palindrome.
  static bool is_palindrome_fuel(uint64_t fuel, const List<uint64_t> &s);
  static bool is_palindrome(const List<uint64_t> &s);
  /// `string_subsequences s` generates all subsequences treating list as
  /// string.
  static List<List<uint64_t>> string_subsequences(const List<uint64_t> &s);
  /// `run_length_groups l` groups consecutive runs into sublist lengths.
  static List<uint64_t> run_length_groups_aux(uint64_t prev, uint64_t count,
                                              const List<uint64_t> &l);
  static List<uint64_t> run_length_groups(const List<uint64_t> &l);
  /// `is_prefix_of l1 l2` checks if l1 is a prefix of l2.
  static bool is_prefix_of(const List<uint64_t> &l1, const List<uint64_t> &l2);
  /// `lis l` longest increasing subsequence (greedy, not optimal).
  static List<uint64_t> lis(const List<uint64_t> &l);

  /// `take_while p l` takes elements while predicate holds.
  template <typename F0>
  static List<uint64_t> take_while(F0 &&p, const List<uint64_t> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<uint64_t>> _root{};
    std::shared_ptr<List<uint64_t>> *_write = nullptr;
    const List<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
        auto _value = List<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
        if (p(x)) {
          auto _cell = List<uint64_t>::Cons(x, nullptr);
          List<uint64_t> &_node =
              _write ? *(*_write =
                             std::make_shared<List<uint64_t>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
          cur_l = xs.get();
          continue;
        } else {
          auto _value = List<uint64_t>::nil();
          (_write ? *(*_write =
                          std::make_shared<List<uint64_t>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        }
      }
    }
    return std::move(*_root);
  }

  /// `drop_while p l` drops elements while predicate holds.
  template <typename F0>
  static List<uint64_t> drop_while(F0 &&p, const List<uint64_t> &l) {
    // Tail recursion as a loop.
    const List<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
        return List<uint64_t>::nil();
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
        if (p(x)) {
          cur_l = xs.get();
        } else {
          return List<uint64_t>::cons(x, crane::shared_child(xs));
        }
      }
    }
  }

  /// Helper: check if element is in list.
  static bool elem(uint64_t x, const List<uint64_t> &l);
  /// Helper: filter list.
  static List<uint64_t> filter_ne(uint64_t x, const List<uint64_t> &l);
  /// `nub l` removes duplicates from list.
  static List<uint64_t> nub_fuel(uint64_t fuel, const List<uint64_t> &l);
  static List<uint64_t> nub(const List<uint64_t> &l);
  /// `group l` groups consecutive equal elements.
  static List<List<uint64_t>> group_fuel(uint64_t fuel,
                                         const List<uint64_t> &l);
  static List<List<uint64_t>> group(const List<uint64_t> &l);
  /// Helper: get head with default.
  static uint64_t head_or(uint64_t default_, const List<uint64_t> &l);
  /// `remove_if_sum_even l` removes elements where sum with next is even.
  static List<uint64_t> remove_if_sum_even(const List<uint64_t> &l);

  /// `bool_all p l` checks if all elements satisfy predicate (forall with
  /// \&\&).
  ///
  /// @tparam F0 callable for parameter @p p
  template <typename F0>
    requires std::is_invocable_r_v<bool, F0 &, uint64_t &>
  static bool bool_all(F0 &&p, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of bool_all.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_bool_all {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_bool_all>;
    bool _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = true;
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_bool_all{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_bool_all>(_popped));
        _stack.pop_back();
        _result = p(x) && _result;
      }
    }
    return _result;
  }

  /// `run_length_encode l` encodes consecutive runs: `1,1,2,2,2` -\>
  /// `(1,2),(2,3)`.
  static List<std::pair<uint64_t, uint64_t>>
  run_length_encode_fuel(uint64_t fuel, const List<uint64_t> &l);
  static List<std::pair<uint64_t, uint64_t>>
  run_length_encode(const List<uint64_t> &l);
  /// `between lo hi l` filters elements in range `lo, hi`.
  static List<uint64_t> between(uint64_t lo, uint64_t hi,
                                const List<uint64_t> &l);
};
