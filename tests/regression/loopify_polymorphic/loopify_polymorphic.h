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

struct LoopifyPolymorphic {
  template <typename A> static uint64_t poly_length(const List<A> &l) {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, xs] = std::get<typename List<A>::Cons>(cur_l->v());
        ++_pending;
        cur_l = xs.get();
      }
    }
  }

  template <typename A> static List<A> poly_reverse(const List<A> &l) {
    // Explicit stack for the non-tail recursion of poly_reverse.
    struct _call {
      const List<A> *l;
    };

    struct _after_poly_reverse {
      A x;
    };

    using _frame = std::variant<_call, _after_poly_reverse>;
    List<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<A> &l = *l_ptr;
        if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
          _result = List<A>::nil();
        } else {
          const auto &[x, xs] = std::get<typename List<A>::Cons>(l.v());
          _stack.emplace_back(_after_poly_reverse{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_poly_reverse>(_popped));
        _stack.pop_back();
        _result = _result.app(List<A>::cons(std::move(x), List<A>::nil()));
      }
    }
    return _result;
  }

  template <typename A>
  static List<A> poly_append(const List<A> &l1, List<A> l2) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur_l1 = &l1;
    while (true) {
      if (std::holds_alternative<typename List<A>::Nil>(cur_l1->v())) {
        auto _value = std::move(l2);
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename List<A>::Cons>(cur_l1->v());
        auto _cell = typename List<A>::Cons(x, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur_l1 = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  template <typename A> static std::optional<A> poly_last(const List<A> &l) {
    // Tail recursion as a loop.
    const List<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
        return std::optional<A>();
      } else {
        const auto &[x, xs] = std::get<typename List<A>::Cons>(cur_l->v());
        auto &&_sv = *xs;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          return std::make_optional<A>(x);
        } else {
          cur_l = xs.get();
        }
      }
    }
  }

  template <typename A> static List<A> poly_take(uint64_t n, const List<A> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur_l = &l;
    while (true) {
      if (n == 0) {
        auto _value = List<A>::nil();
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      uint64_t n_ = n - 1;
      if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
        auto _value = List<A>::nil();
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename List<A>::Cons>(cur_l->v());
        auto _cell = typename List<A>::Cons(x, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        n = n_;
        continue;
      }
    }
    return std::move(*_root);
  }

  template <typename A> static List<A> poly_drop(uint64_t n, const List<A> &l) {
    // Tail recursion as a loop.
    const List<A> *cur_l = &l;
    while (n != 0) {
      uint64_t n_ = n - 1;
      if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
        return List<A>::nil();
      } else {
        const auto &[_, xs] = std::get<typename List<A>::Cons>(cur_l->v());
        cur_l = xs.get();
        n = n_;
      }
    }
    return *cur_l;
  }

  template <typename A>
  static std::optional<A> poly_nth(uint64_t n, const List<A> &l) {
    // Tail recursion as a loop.
    const List<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
        return std::optional<A>();
      } else {
        const auto &[x, xs] = std::get<typename List<A>::Cons>(cur_l->v());
        if (n == 0) {
          return std::make_optional<A>(x);
        }
        cur_l = xs.get();
        n = std::sub_sat(n, UINT64_C(1));
      }
    }
  }

  template <typename A, typename F0>
  static List<A> poly_filter(F0 &&p, const List<A> &l) {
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
        }
        cur_l = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<B, F0 &, const A &>
  static List<B> poly_map(F0 &&f, const List<A> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<B>> _root{};
    std::shared_ptr<List<B>> *_write = nullptr;
    const List<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
        auto _value = List<B>::nil();
        (_write ? *(*_write = std::make_shared<List<B>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename List<A>::Cons>(cur_l->v());
        auto _cell = typename List<B>::Cons(f(x), nullptr);
        List<B> &_node =
            _write ? *(*_write = std::make_shared<List<B>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<B>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  template <typename A, typename B>
  static List<std::pair<A, B>> poly_zip(const List<A> &l1, const List<B> &l2) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<std::pair<A, B>>> _root{};
    std::shared_ptr<List<std::pair<A, B>>> *_write = nullptr;
    const List<B> *cur_l2 = &l2;
    const List<A> *cur_l1 = &l1;
    while (true) {
      if (std::holds_alternative<typename List<A>::Nil>(cur_l1->v())) {
        auto _value = List<std::pair<A, B>>::nil();
        (_write ? *(*_write = std::make_shared<List<std::pair<A, B>>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename List<A>::Cons>(cur_l1->v());
        if (std::holds_alternative<typename List<B>::Nil>(cur_l2->v())) {
          auto _value = List<std::pair<A, B>>::nil();
          (_write ? *(*_write = std::make_shared<List<std::pair<A, B>>>(
                          std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[y, ys] = std::get<typename List<B>::Cons>(cur_l2->v());
          auto _cell = typename List<std::pair<A, B>>::Cons(
              std::make_pair(x, y), nullptr);
          List<std::pair<A, B>> &_node = _write
              ? *(*_write =
                      std::make_shared<List<std::pair<A, B>>>(std::move(_cell)))
              : _root.emplace(std::move(_cell));
          _write =
              &std::get<typename List<std::pair<A, B>>::Cons>(_node.v_mut()).l;
          cur_l2 = ys.get();
          cur_l1 = xs.get();
          continue;
        }
      }
    }
    return std::move(*_root);
  }

  template <typename A, typename B>
  static std::pair<List<A>, List<B>>
  poly_unzip(const List<std::pair<A, B>> &l) {
    // Explicit stack for the non-tail recursion of poly_unzip.
    struct _call {
      const List<std::pair<A, B>> *l;
    };

    struct _after_poly_unzip {
      A a;
      B b;
    };

    using _frame = std::variant<_call, _after_poly_unzip>;
    std::pair<List<A>, List<B>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<std::pair<A, B>> &l = *l_ptr;
        if (std::holds_alternative<typename List<std::pair<A, B>>::Nil>(l.v())) {
          _result = std::make_pair(List<A>::nil(), List<B>::nil());
        } else {
          const auto &[p, rest] =
              std::get<typename List<std::pair<A, B>>::Cons>(l.v());
          const auto &[a, b] = p;
          _stack.emplace_back(_after_poly_unzip{a, b});
          _stack.emplace_back(_call{rest.get()});
        }
      } else {
        auto [a, b] = std::move(std::get<_after_poly_unzip>(_popped));
        _stack.pop_back();
        auto [as_, bs] = std::move(_result);
        _result = std::make_pair(List<A>::cons(std::move(a), std::move(as_)),
                                 List<B>::cons(std::move(b), std::move(bs)));
      }
    }
    return _result;
  }

  template <typename A, typename F0>
  static std::pair<List<A>, List<A>> poly_partition(F0 &&p, const List<A> &l) {
    // Explicit stack for the non-tail recursion of poly_partition.
    struct _call {
      const List<A> *l;
    };

    struct _after_poly_partition {
      A x;
    };

    using _frame = std::variant<_call, _after_poly_partition>;
    std::pair<List<A>, List<A>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<A> &l = *l_ptr;
        if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
          _result = std::make_pair(List<A>::nil(), List<A>::nil());
        } else {
          const auto &[x, xs] = std::get<typename List<A>::Cons>(l.v());
          _stack.emplace_back(_after_poly_partition{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_poly_partition>(_popped));
        _stack.pop_back();
        auto [trues, falses] = std::move(_result);
        if (p(x)) {
          _result = std::make_pair(
              List<A>::cons(std::move(x), std::move(trues)), std::move(falses));
        } else {
          _result = std::make_pair(
              std::move(trues), List<A>::cons(std::move(x), std::move(falses)));
        }
      }
    }
    return _result;
  }

  template <typename A, typename F0>
  static bool poly_member(F0 &&eq, const A &x, const List<A> &l) {
    // Tail recursion as a loop.
    const List<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
        return false;
      } else {
        const auto &[y, ys] = std::get<typename List<A>::Cons>(cur_l->v());
        if (eq(x, y)) {
          return true;
        }
        cur_l = ys.get();
      }
    }
  }

  template <typename A> static List<A> poly_replicate(uint64_t n, const A &x) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    while (n != 0) {
      auto _cell = typename List<A>::Cons(x, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
      --n;
      continue;
    }
    auto _value = List<A>::nil();
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  static uint64_t nat_length(const List<uint64_t> &l);
  static List<uint64_t> nat_reverse(const List<uint64_t> &l);
  static List<uint64_t> nat_append(const List<uint64_t> &l1, List<uint64_t> l2);
  static std::optional<uint64_t> nat_last(const List<uint64_t> &l);
  static List<uint64_t> nat_take(uint64_t n, const List<uint64_t> &l);
  static List<uint64_t> nat_drop(uint64_t n, const List<uint64_t> &l);
  static std::optional<uint64_t> nat_nth(uint64_t n, const List<uint64_t> &l);
  static bool nat_eq(uint64_t n, uint64_t m);
  static bool is_even(uint64_t x);

  template <typename F0>
  static List<uint64_t> nat_filter(F0 &&p, const List<uint64_t> &l) {
    return poly_filter<uint64_t>(p, l);
  }

  template <typename F0>
  static List<uint64_t> nat_map(F0 &&f, const List<uint64_t> &l) {
    return poly_map<uint64_t, uint64_t>(f, l);
  }

  template <typename F0>
  static std::pair<List<uint64_t>, List<uint64_t>>
  nat_partition(F0 &&p, const List<uint64_t> &l) {
    return poly_partition<uint64_t>(p, l);
  }

  static bool nat_member(uint64_t x, const List<uint64_t> &l);
  static List<uint64_t> nat_replicate(uint64_t n, uint64_t x);
};
