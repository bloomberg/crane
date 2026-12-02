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

struct LoopifyHofs {
  /// `foldl1 f l` folds from left with no initial value. Returns 0 for empty
  /// list.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename A, typename F0>
    requires std::is_invocable_r_v<A, F0 &, A &&, const A &>
  static A foldl1_aux(F0 &&f, A acc, const List<A> &l) {
    // Tail recursion as a loop.
    const List<A> *cur_l = &l;
    A cur_acc = std::move(acc);
    while (true) {
      if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
        return cur_acc;
      } else {
        const auto &[x, xs] = std::get<typename List<A>::Cons>(cur_l->v());
        cur_l = xs.get();
        cur_acc = f(std::move(cur_acc), x);
      }
    }
  }

  template <typename A, typename F0>
  static A foldl1(F0 &&f, A default_, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    } else {
      const auto &[x, xs] = std::get<typename List<A>::Cons>(l.v());
      return foldl1_aux<A>(f, x, *xs);
    }
  }

  /// `forall_ p l` checks if all elements satisfy predicate p.
  template <typename A, typename F0>
  static bool forall_(F0 &&p, const List<A> &l) {
    // Tail recursion as a loop.
    const List<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
        return true;
      } else {
        const auto &[x, xs] = std::get<typename List<A>::Cons>(cur_l->v());
        if (p(x)) {
          cur_l = xs.get();
        } else {
          return false;
        }
      }
    }
  }

  /// `exists_fn p l` checks if any element satisfies predicate p.
  template <typename A, typename F0>
  static bool exists_fn(F0 &&p, const List<A> &l) {
    // Tail recursion as a loop.
    const List<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
        return false;
      } else {
        const auto &[x, xs] = std::get<typename List<A>::Cons>(cur_l->v());
        if (p(x)) {
          return true;
        }
        cur_l = xs.get();
      }
    }
  }

  /// `drop_while p l` drops elements while predicate holds.
  template <typename A, typename F0>
  static List<A> drop_while(F0 &&p, const List<A> &l) {
    // Tail recursion as a loop.
    const List<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
        return List<A>::nil();
      } else {
        const auto &[x, xs] = std::get<typename List<A>::Cons>(cur_l->v());
        if (p(x)) {
          cur_l = xs.get();
        } else {
          return List<A>::cons(x, crane::shared_child(xs));
        }
      }
    }
  }

  /// `take_while p l` takes elements while predicate holds.
  template <typename A, typename F0>
  static List<A> take_while(F0 &&p, const List<A> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
        auto _value = List<A>::nil();
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename List<A>::Cons>(cur_l->v());
        if (p(x)) {
          auto _cell = typename List<A>::Cons(x, nullptr);
          List<A> &_node =
              _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
          cur_l = xs.get();
          continue;
        } else {
          auto _value = List<A>::nil();
          (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        }
      }
    }
    return std::move(*_root);
  }

  /// `flat_map f l` maps f and flattens results.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<List<B>, F0 &, A &>
  static List<B> flat_map(F0 &&f, const List<A> &l) {
    // Explicit stack for the non-tail recursion of flat_map.
    struct _call {
      const List<A> *l;
    };

    struct _after_flat_map {
      A x;
    };

    using _frame = std::variant<_call, _after_flat_map>;
    List<B> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<A> &l = *l_ptr;
        if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
          _result = List<B>::nil();
        } else {
          const auto &[x, xs] = std::get<typename List<A>::Cons>(l.v());
          _stack.emplace_back(_after_flat_map{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_flat_map>(_popped));
        _stack.pop_back();
        _result = f(x).app(std::move(_result));
      }
    }
    return _result;
  }

  /// `all_pairs l1 l2` returns all pairs from two lists.
  template <typename A, typename B>
  static List<std::pair<A, B>> all_pairs(const List<A> &l1, const List<B> &l2) {
    // Explicit stack for the non-tail recursion of all_pairs.
    struct _call {
      const List<A> *l1;
    };

    struct _after_all_pairs {
      A x;
    };

    using _frame = std::variant<_call, _after_all_pairs>;
    List<std::pair<A, B>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l1});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l1_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<A> &l1 = *l1_ptr;
        auto pair_with =
            [&](const A &x, const List<B> &l) -> List<std::pair<A, B>> {
              // Explicit stack for the non-tail recursion of pair_with.
              struct _call {
                const List<B> *l;
              };

              struct _after_pair_with {
                B y;
              };

              using _frame = std::variant<_call, _after_pair_with>;
              List<std::pair<A, B>> _result{};
              crane::small_vector<_frame> _stack;
              _stack.emplace_back(_call{&l});
              while (!_stack.empty()) {
                _frame &_popped = _stack.back();
                if (std::holds_alternative<_call>(_popped)) {
                  auto [l_ptr] = std::move(std::get<_call>(_popped));
                  _stack.pop_back();
                  const List<B> &l = *l_ptr;
                  if (std::holds_alternative<typename List<B>::Nil>(l.v())) {
                    _result = List<std::pair<A, B>>::nil();
                  } else {
                    const auto &[y, ys] =
                        std::get<typename List<B>::Cons>(l.v());
                    _stack.emplace_back(_after_pair_with{y});
                    _stack.emplace_back(_call{ys.get()});
                  }
                } else {
                  auto [y] = std::move(std::get<_after_pair_with>(_popped));
                  _stack.pop_back();
                  _result = List<std::pair<A, B>>::cons(
                      std::make_pair(x, std::move(y)), std::move(_result));
                }
              }
              return _result;
            };
        if (std::holds_alternative<typename List<A>::Nil>(l1.v())) {
          _result = List<std::pair<A, B>>::nil();
        } else {
          const auto &[x, xs] = std::get<typename List<A>::Cons>(l1.v());
          _stack.emplace_back(_after_all_pairs{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_all_pairs>(_popped));
        _stack.pop_back();
        auto pair_with =
            [&](const A &x, const List<B> &l) -> List<std::pair<A, B>> {
              // Explicit stack for the non-tail recursion of pair_with.
              struct _call {
                const List<B> *l;
              };

              struct _after_pair_with {
                B y;
              };

              using _frame = std::variant<_call, _after_pair_with>;
              List<std::pair<A, B>> _result{};
              crane::small_vector<_frame> _stack;
              _stack.emplace_back(_call{&l});
              while (!_stack.empty()) {
                _frame &_popped = _stack.back();
                if (std::holds_alternative<_call>(_popped)) {
                  auto [l_ptr] = std::move(std::get<_call>(_popped));
                  _stack.pop_back();
                  const List<B> &l = *l_ptr;
                  if (std::holds_alternative<typename List<B>::Nil>(l.v())) {
                    _result = List<std::pair<A, B>>::nil();
                  } else {
                    const auto &[y, ys] =
                        std::get<typename List<B>::Cons>(l.v());
                    _stack.emplace_back(_after_pair_with{y});
                    _stack.emplace_back(_call{ys.get()});
                  }
                } else {
                  auto [y] = std::move(std::get<_after_pair_with>(_popped));
                  _stack.pop_back();
                  _result = List<std::pair<A, B>>::cons(
                      std::make_pair(x, std::move(y)), std::move(_result));
                }
              }
              return _result;
            };
        _result = pair_with(std::move(x), l2).app(std::move(_result));
      }
    }
    return _result;
  }

  /// `find_indices p l` finds all indices where p is true.
  template <typename F0>
  static List<uint64_t> find_indices_aux(F0 &&p, const List<uint64_t> &l,
                                         uint64_t i) {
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
          auto _cell = List<uint64_t>::Cons(i, nullptr);
          List<uint64_t> &_node =
              _write ? *(*_write =
                             std::make_shared<List<uint64_t>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
          ++i;
          cur_l = xs.get();
          continue;
        }
        ++i;
        cur_l = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  template <typename F0>
  static List<uint64_t> find_indices(F0 &&p, const List<uint64_t> &l) {
    return find_indices_aux(p, l, 0);
  }

  /// `delete_by eq x l` deletes first element equal to x.
  template <typename F0>
  static List<uint64_t> delete_by(F0 &&eq, uint64_t x,
                                  const List<uint64_t> &l) {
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
        const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l->v());
        if (eq(x, y)) {
          auto _value = *ys;
          (_write ? *(*_write =
                          std::make_shared<List<uint64_t>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        }
        auto _cell = List<uint64_t>::Cons(y, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = ys.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  /// `is_prefix_of l1 l2` checks if l1 is a prefix of l2.
  static bool is_prefix_of(const List<uint64_t> &l1, const List<uint64_t> &l2);
  /// `lookup_all key l` finds all values associated with key in association
  /// list.
  static List<uint64_t>
  lookup_all(uint64_t key, const List<std::pair<uint64_t, uint64_t>> &l);

  /// `scanl f acc l` scan from left with accumulator.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, uint64_t &, const uint64_t &>
  static List<uint64_t> scanl(F0 &&f, uint64_t acc, const List<uint64_t> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<uint64_t>> _root{};
    std::shared_ptr<List<uint64_t>> *_write = nullptr;
    const List<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
        auto _value = List<uint64_t>::cons(acc, List<uint64_t>::nil());
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
        auto _cell = List<uint64_t>::Cons(acc, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        acc = f(acc, x);
        continue;
      }
    }
    return std::move(*_root);
  }

  /// `scanl1 f l` like scanl but no initial value, uses first element.
  template <typename F1>
  static List<uint64_t> scanl1_fuel(uint64_t fuel, F1 &&f,
                                    const List<uint64_t> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<uint64_t>> _root{};
    std::shared_ptr<List<uint64_t>> *_write = nullptr;
    List<uint64_t> cur_l = l;
    while (true) {
      if (fuel == 0) {
        auto _value = cur_l;
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      uint64_t g = fuel - 1;
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l.v())) {
        auto _value = List<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, l0] = std::get<List<uint64_t>::Cons>(cur_l.v());
        auto &&_sv0 = *l0;
        if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
          auto _value = List<uint64_t>::cons(x, List<uint64_t>::nil());
          (_write ? *(*_write =
                          std::make_shared<List<uint64_t>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[y, rest] = std::get<List<uint64_t>::Cons>(_sv0.v());
          auto _cell = List<uint64_t>::Cons(x, nullptr);
          List<uint64_t> &_node =
              _write ? *(*_write =
                             std::make_shared<List<uint64_t>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
          cur_l = List<uint64_t>::cons(f(x, y), crane::shared_child(rest));
          fuel = g;
          continue;
        }
      }
    }
    return std::move(*_root);
  }

  template <typename F0>
  static List<uint64_t> scanl1(F0 &&f, const List<uint64_t> &l) {
    return scanl1_fuel(l.length(), f, l);
  }

  /// `foldr1 f l` fold right with no initial value.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, uint64_t &, uint64_t &>
  static uint64_t foldr1(F0 &&f, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of foldr1.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_foldr1 {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_foldr1>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = 0;
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          auto &&_sv = *xs;
          if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
            _result = std::move(x);
          } else {
            _stack.emplace_back(_after_foldr1{x});
            _stack.emplace_back(_call{xs.get()});
          }
        }
      } else {
        auto [x] = std::move(std::get<_after_foldr1>(_popped));
        _stack.pop_back();
        _result = f(x, _result);
      }
    }
    return _result;
  }

  /// Helper: get head of list with default.
  static uint64_t head_default(uint64_t default_, const List<uint64_t> &l);

  /// `scanr f acc l` scan from right.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, uint64_t &, uint64_t &>
  static List<uint64_t> scanr(F0 &&f, uint64_t acc, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of scanr.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_scanr {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_scanr>;
    List<uint64_t> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = List<uint64_t>::cons(acc, List<uint64_t>::nil());
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_scanr{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_scanr>(_popped));
        _stack.pop_back();
        List<uint64_t> rest = std::move(_result);
        uint64_t h = head_default(acc, rest);
        _result = List<uint64_t>::cons(f(x, h), std::move(rest));
      }
    }
    return _result;
  }

  /// `scanr1 f l` scanr with no initial value.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, uint64_t &, uint64_t &>
  static List<uint64_t> scanr1(F0 &&f, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of scanr1.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_scanr1 {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_scanr1>;
    List<uint64_t> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = List<uint64_t>::nil();
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          auto &&_sv = *xs;
          if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
            _result = List<uint64_t>::cons(x, List<uint64_t>::nil());
          } else {
            _stack.emplace_back(_after_scanr1{x});
            _stack.emplace_back(_call{xs.get()});
          }
        }
      } else {
        auto [x] = std::move(std::get<_after_scanr1>(_popped));
        _stack.pop_back();
        List<uint64_t> rest = std::move(_result);
        uint64_t h = head_default(x, rest);
        _result = List<uint64_t>::cons(f(x, h), std::move(rest));
      }
    }
    return _result;
  }

  /// `mapcat f l` maps f and concatenates results (concat_map).
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename A, typename F0>
    requires std::is_invocable_r_v<List<A>, F0 &, uint64_t &>
  static List<A> mapcat(F0 &&f, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of mapcat.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_mapcat {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_mapcat>;
    List<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = List<A>::nil();
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_mapcat{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_mapcat>(_popped));
        _stack.pop_back();
        _result = f(x).app(std::move(_result));
      }
    }
    return _result;
  }

  /// `map_maybe f l` maps f and filters out None results.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename F0>
    requires std::is_invocable_r_v<std::optional<uint64_t>, F0 &, uint64_t &>
  static List<uint64_t> map_maybe(F0 &&f, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of map_maybe.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_map_maybe {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_map_maybe>;
    List<uint64_t> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = List<uint64_t>::nil();
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_map_maybe{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_map_maybe>(_popped));
        _stack.pop_back();
        List<uint64_t> rest = std::move(_result);
        auto _cs = f(x);
        if (_cs.has_value()) {
          const uint64_t &y = *_cs;
          _result = List<uint64_t>::cons(y, std::move(rest));
        } else {
          _result = std::move(rest);
        }
      }
    }
    return _result;
  }

  /// `bool_all p l` checks if all elements satisfy p (same as forall_).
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

  /// `merge_by cmp l1 l2` merges two lists using comparison function.
  template <typename F1>
  static List<uint64_t> merge_by_fuel(uint64_t fuel, F1 &&cmp,
                                      const List<uint64_t> &l1,
                                      const List<uint64_t> &l2) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<uint64_t>> _root{};
    std::shared_ptr<List<uint64_t>> *_write = nullptr;
    const List<uint64_t> *cur_l2 = &l2;
    const List<uint64_t> *cur_l1 = &l1;
    while (true) {
      if (fuel == 0) {
        auto _value = *cur_l1;
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      uint64_t f = fuel - 1;
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l1->v())) {
        auto _value = *cur_l2;
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l1->v());
        if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
          auto _value = *cur_l1;
          (_write ? *(*_write =
                          std::make_shared<List<uint64_t>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2->v());
          if (cmp(x, y) <= 0) {
            auto _cell = List<uint64_t>::Cons(x, nullptr);
            List<uint64_t> &_node =
                _write ? *(*_write = std::make_shared<List<uint64_t>>(
                               std::move(_cell)))
                       : _root.emplace(std::move(_cell));
            _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
            cur_l2 = &*cur_l2;
            cur_l1 = xs.get();
            fuel = f;
            continue;
          } else {
            auto _cell = List<uint64_t>::Cons(y, nullptr);
            List<uint64_t> &_node =
                _write ? *(*_write = std::make_shared<List<uint64_t>>(
                               std::move(_cell)))
                       : _root.emplace(std::move(_cell));
            _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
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
  static List<uint64_t> merge_by(F0 &&cmp, const List<uint64_t> &l1,
                                 const List<uint64_t> &l2) {
    return merge_by_fuel(l1.length() + l2.length(), cmp, l1, l2);
  }

  /// `max_by f l` finds element with maximum f value.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, const uint64_t &> &&
             std::is_invocable_r_v<uint64_t, F0 &, uint64_t &>
  static uint64_t max_by(F0 &&f, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of max_by.
    struct _call {
      const List<uint64_t> *l;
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
        const List<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = 0;
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          auto &&_sv = *xs;
          if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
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
        if (rest_max <= fx) {
          _result = fx;
        } else {
          _result = rest_max;
        }
      }
    }
    return _result;
  }

  /// `iterate f n x` generates `x, f(x), f(f(x)), ...` of length n.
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

  /// `maximum_by cmp l` finds maximum element by comparison function.
  template <typename F0>
  static uint64_t maximum_by(F0 &&cmp, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of maximum_by.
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
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = 0;
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          auto &&_sv = *xs;
          if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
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
        if (0 <= cmp(x, m)) {
          _result = x;
        } else {
          _result = m;
        }
      }
    }
    return _result;
  }

  /// `fold_right f l acc` folds from the right.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, uint64_t &, uint64_t &>
  static uint64_t fold_right(F0 &&f, const List<uint64_t> &l, uint64_t acc) {
    // Explicit stack for the non-tail recursion of fold_right.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_fold_right {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_fold_right>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = acc;
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_fold_right{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_fold_right>(_popped));
        _stack.pop_back();
        _result = f(x, _result);
      }
    }
    return _result;
  }

  /// `partition p l` partitions list into (satisfies p, doesn't satisfy p).
  template <typename F0>
  static std::pair<List<uint64_t>, List<uint64_t>>
  partition(F0 &&p, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of partition.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_partition {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_partition>;
    std::pair<List<uint64_t>, List<uint64_t>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result =
              std::make_pair(List<uint64_t>::nil(), List<uint64_t>::nil());
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_partition{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_partition>(_popped));
        _stack.pop_back();
        auto [yes, no] = std::move(_result);
        if (p(x)) {
          _result = std::make_pair(List<uint64_t>::cons(x, std::move(yes)),
                                   std::move(no));
        } else {
          _result = std::make_pair(std::move(yes),
                                   List<uint64_t>::cons(x, std::move(no)));
        }
      }
    }
    return _result;
  }

  /// `subsequences l` generates all subsequences of l: `1,2` -\>
  /// `],[1],[2],[1,2`.
  static List<List<uint64_t>> subsequences(const List<uint64_t> &l);
  /// Helper: pair element with all elements in list.
  static List<std::pair<uint64_t, uint64_t>>
  pair_with_all(uint64_t x, const List<uint64_t> &l);
  /// `cartesian l1 l2` computes cartesian product of two lists.
  static List<std::pair<uint64_t, uint64_t>>
  cartesian(const List<uint64_t> &l1, const List<uint64_t> &l2);
  /// `longest_run l` finds the longest consecutive run of equal elements.
  /// Matches on recursive result to decide behavior.
  static List<uint64_t> longest_run_fuel(uint64_t fuel,
                                         const List<uint64_t> &l);
  static List<uint64_t> longest_run(const List<uint64_t> &l);

  /// `any p l` checks if any element satisfies predicate (same as exists_fn but
  /// different name).
  template <typename F0> static bool any(F0 &&p, const List<uint64_t> &l) {
    // Tail recursion as a loop.
    const List<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
        return false;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
        if (p(x)) {
          return true;
        }
        cur_l = xs.get();
      }
    }
  }

  /// `all p l` checks if all elements satisfy predicate (same as forall_ but
  /// different name).
  template <typename F0> static bool all(F0 &&p, const List<uint64_t> &l) {
    // Tail recursion as a loop.
    const List<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
        return true;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
        if (p(x)) {
          cur_l = xs.get();
        } else {
          return false;
        }
      }
    }
  }

  /// `filter_not p l` filters elements that don't satisfy predicate.
  template <typename F0>
  static List<uint64_t> filter_not(F0 &&p, const List<uint64_t> &l) {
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
          cur_l = xs.get();
          continue;
        }
        auto _cell = List<uint64_t>::Cons(x, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  /// `span_split p l` splits at first element that doesn't satisfy p.
  template <typename F0>
  static std::pair<List<uint64_t>, List<uint64_t>>
  span_split(F0 &&p, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of span_split.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_span_split {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_span_split>;
    std::pair<List<uint64_t>, List<uint64_t>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result =
              std::make_pair(List<uint64_t>::nil(), List<uint64_t>::nil());
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          if (p(x)) {
            _stack.emplace_back(_after_span_split{x});
            _stack.emplace_back(_call{xs.get()});
          } else {
            _result = std::make_pair(
                List<uint64_t>::nil(),
                List<uint64_t>::cons(x, crane::shared_child(xs)));
          }
        }
      } else {
        auto [x] = std::move(std::get<_after_span_split>(_popped));
        _stack.pop_back();
        auto [taken, rest] = std::move(_result);
        _result = std::make_pair(List<uint64_t>::cons(x, std::move(taken)),
                                 std::move(rest));
      }
    }
    return _result;
  }

  /// `group_by_eq eq l` groups consecutive elements by equality function.
  template <typename F1>
  static List<List<uint64_t>> group_by_eq_fuel(uint64_t fuel, F1 &&eq,
                                               const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of group_by_eq_fuel.
    struct _call {
      const List<uint64_t> *l;
      uint64_t fuel;
    };

    struct _after_group_by_eq_fuel {
      uint64_t x;
    };

    struct _after_group_by_eq_fuel_in_false {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_group_by_eq_fuel,
                                _after_group_by_eq_fuel_in_false>;
    List<List<uint64_t>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l, fuel});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr, fuel] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<uint64_t> &l = *l_ptr;
        if (fuel == 0) {
          _result = List<List<uint64_t>>::nil();
        } else {
          uint64_t f = fuel - 1;
          if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
            _result = List<List<uint64_t>>::nil();
          } else {
            const auto &[x, ys] = std::get<List<uint64_t>::Cons>(l.v());
            auto &&_sv0 = *ys;
            if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
              _result = List<List<uint64_t>>::cons(
                  List<uint64_t>::cons(x, List<uint64_t>::nil()),
                  List<List<uint64_t>>::nil());
            } else {
              const auto &[y, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
              if (eq(x, y)) {
                _stack.emplace_back(_after_group_by_eq_fuel{x});
              } else {
                _stack.emplace_back(_after_group_by_eq_fuel_in_false{x});
              }
              _stack.emplace_back(_call{ys.get(), f});
            }
          }
        }
      } else if (std::holds_alternative<_after_group_by_eq_fuel>(_popped)) {
        auto [x] = std::move(std::get<_after_group_by_eq_fuel>(_popped));
        _stack.pop_back();
        List<List<uint64_t>> _tmp1 = std::move(_result);
        if (std::holds_alternative<List<List<uint64_t>>::Nil>(_tmp1.v_mut())) {
          _result = List<List<uint64_t>>::cons(
              List<uint64_t>::cons(x, List<uint64_t>::nil()),
              List<List<uint64_t>>::nil());
        } else {
          auto &[g, gs] = std::get<List<List<uint64_t>>::Cons>(_tmp1.v_mut());
          _result = List<List<uint64_t>>::cons(
              List<uint64_t>::cons(x, std::move(g)), crane::shared_child(gs));
        }
      } else {
        auto [x] =
            std::move(std::get<_after_group_by_eq_fuel_in_false>(_popped));
        _stack.pop_back();
        _result = List<List<uint64_t>>::cons(
            List<uint64_t>::cons(x, List<uint64_t>::nil()), std::move(_result));
      }
    }
    return _result;
  }

  template <typename F0>
  static List<List<uint64_t>> group_by_eq(F0 &&eq, const List<uint64_t> &l) {
    return group_by_eq_fuel(l.length(), eq, l);
  }

  /// `power_set l` generates all subsets.
  static List<List<uint64_t>> power_set(const List<uint64_t> &l);

  /// `map_accum_l f acc l` maps with accumulator threading.
  template <typename F0>
  static std::pair<uint64_t, List<uint64_t>>
  map_accum_l(F0 &&f, uint64_t acc, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of map_accum_l.
    struct _call {
      const List<uint64_t> *l;
      uint64_t acc;
    };

    struct _after_map_accum_l {
      uint64_t y;
    };

    using _frame = std::variant<_call, _after_map_accum_l>;
    std::pair<uint64_t, List<uint64_t>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l, acc});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr, acc] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = std::make_pair(acc, List<uint64_t>::nil());
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          auto [acc_, y] = f(acc, x);
          _stack.emplace_back(_after_map_accum_l{y});
          _stack.emplace_back(_call{xs.get(), acc_});
        }
      } else {
        auto [y] = std::move(std::get<_after_map_accum_l>(_popped));
        _stack.pop_back();
        auto [acc_p, ys] = std::move(_result);
        _result = std::make_pair(acc_p, List<uint64_t>::cons(y, std::move(ys)));
      }
    }
    return _result;
  }
};
