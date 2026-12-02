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
};

struct LoopifyFolds {
  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, uint64_t &, const uint64_t &>
  static uint64_t fold_left(F0 &&f, uint64_t acc, const List<uint64_t> &l) {
    // Tail recursion as a loop.
    const List<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
        return acc;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
        cur_l = xs.get();
        acc = f(acc, x);
      }
    }
  }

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

  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, uint64_t &, uint64_t &&>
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
        List<uint64_t> _tmp1 = std::move(_result);
        if (std::holds_alternative<List<uint64_t>::Nil>(_tmp1.v_mut())) {
          _result = List<uint64_t>::cons(acc, List<uint64_t>::nil());
        } else {
          auto &[y, rest] = std::get<List<uint64_t>::Cons>(_tmp1.v_mut());
          _result = List<uint64_t>::cons(f(x, std::move(y)),
                                         crane::shared_child(rest));
        }
      }
    }
    return _result;
  }

  template <typename F1>
  static uint64_t foldl1_fuel(uint64_t fuel, F1 &&f, const List<uint64_t> &l) {
    // Tail recursion as a loop.
    List<uint64_t> cur_l = l;
    while (fuel != 0) {
      uint64_t fuel_ = fuel - 1;
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l.v())) {
        return 0;
      } else {
        const auto &[x, l0] = std::get<List<uint64_t>::Cons>(cur_l.v());
        auto &&_sv0 = *l0;
        if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
          return x;
        } else {
          const auto &[y, rest] = std::get<List<uint64_t>::Cons>(_sv0.v());
          cur_l = List<uint64_t>::cons(f(x, y), crane::shared_child(rest));
          fuel = fuel_;
        }
      }
    }
    return 0;
  }

  template <typename F0>
  static uint64_t foldl1(F0 &&f, const List<uint64_t> &l) {
    return foldl1_fuel(l.length(), f, l);
  }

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

  template <typename F0>
  static std::pair<uint64_t, List<uint64_t>>
  map_accum(F0 &&f, uint64_t acc, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of map_accum.
    struct _call {
      const List<uint64_t> *l;
      uint64_t acc;
    };

    struct _after_map_accum {
      uint64_t y;
    };

    using _frame = std::variant<_call, _after_map_accum>;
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
          _stack.emplace_back(_after_map_accum{y});
          _stack.emplace_back(_call{xs.get(), acc_});
        }
      } else {
        auto [y] = std::move(std::get<_after_map_accum>(_popped));
        _stack.pop_back();
        auto [final_acc, ys] = std::move(_result);
        _result =
            std::make_pair(final_acc, List<uint64_t>::cons(y, std::move(ys)));
      }
    }
    return _result;
  }

  template <typename F0>
  static List<uint64_t> iterate_accum(F0 &&f, uint64_t n, uint64_t x) {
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

  template <typename F1>
  static List<uint64_t> unfold_fuel(uint64_t fuel, F1 &&f, uint64_t seed) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<uint64_t>> _root{};
    std::shared_ptr<List<uint64_t>> *_write = nullptr;
    while (fuel != 0) {
      uint64_t fuel_ = fuel - 1;
      auto [x, next_seed] = f(seed);
      auto _cell = List<uint64_t>::Cons(x, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      seed = next_seed;
      fuel = fuel_;
      continue;
    }
    auto _value = List<uint64_t>::nil();
    (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  template <typename F1>
  static List<uint64_t> unfold(uint64_t fuel, F1 &&f, uint64_t seed) {
    return unfold_fuel(fuel, f, seed);
  }
};
