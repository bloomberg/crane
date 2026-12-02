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
};

struct LoopifyPredicates {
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
          return *cur_l;
        }
      }
    }
  }

  template <typename F0>
  static std::pair<List<uint64_t>, List<uint64_t>>
  span(F0 &&p, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of span.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_span {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_span>;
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
            _stack.emplace_back(_after_span{x});
            _stack.emplace_back(_call{xs.get()});
          } else {
            _result = std::make_pair(List<uint64_t>::nil(), l);
          }
        }
      } else {
        auto [x] = std::move(std::get<_after_span>(_popped));
        _stack.pop_back();
        auto [yes, no] = std::move(_result);
        _result = std::make_pair(List<uint64_t>::cons(x, std::move(yes)),
                                 std::move(no));
      }
    }
    return _result;
  }

  template <typename F0>
  static std::pair<List<uint64_t>, List<uint64_t>>
  break_at(F0 &&p, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of break_at.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_break_at {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_break_at>;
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
            _result = std::make_pair(List<uint64_t>::nil(), l);
          } else {
            _stack.emplace_back(_after_break_at{x});
            _stack.emplace_back(_call{xs.get()});
          }
        }
      } else {
        auto [x] = std::move(std::get<_after_break_at>(_popped));
        _stack.pop_back();
        auto [before, after] = std::move(_result);
        _result = std::make_pair(List<uint64_t>::cons(x, std::move(before)),
                                 std::move(after));
      }
    }
    return _result;
  }

  template <typename F0>
  static List<uint64_t> filter(F0 &&p, const List<uint64_t> &l) {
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
        }
        cur_l = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  template <typename F0>
  static List<uint64_t> reject(F0 &&p, const List<uint64_t> &l) {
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

  template <typename F0>
    requires std::is_invocable_r_v<bool, F0 &, uint64_t &>
  static bool forall_pred(F0 &&p, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of forall_pred.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_forall_pred {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_forall_pred>;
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
          _stack.emplace_back(_after_forall_pred{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_forall_pred>(_popped));
        _stack.pop_back();
        _result = p(x) && _result;
      }
    }
    return _result;
  }

  template <typename F0>
    requires std::is_invocable_r_v<bool, F0 &, uint64_t &>
  static bool exists_pred(F0 &&p, const List<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of exists_pred.
    struct _call {
      const List<uint64_t> *l;
    };

    struct _after_exists_pred {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_exists_pred>;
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
          _result = false;
        } else {
          const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_exists_pred{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_exists_pred>(_popped));
        _stack.pop_back();
        _result = p(x) || _result;
      }
    }
    return _result;
  }

  template <typename F0>
  static std::optional<uint64_t> find_index_aux(F0 &&p, const List<uint64_t> &l,
                                                uint64_t idx) {
    // Tail recursion as a loop.
    const List<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
        return std::optional<uint64_t>();
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
        if (p(x)) {
          return std::make_optional<uint64_t>(idx);
        }
        ++idx;
        cur_l = xs.get();
      }
    }
  }

  template <typename F0>
  static std::optional<uint64_t> find_index(F0 &&p, const List<uint64_t> &l) {
    return find_index_aux(p, l, 0);
  }

  template <typename F0>
  static List<uint64_t> find_indices_aux(F0 &&p, const List<uint64_t> &l,
                                         uint64_t idx) {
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
          auto _cell = List<uint64_t>::Cons(idx, nullptr);
          List<uint64_t> &_node =
              _write ? *(*_write =
                             std::make_shared<List<uint64_t>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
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

  template <typename F0>
  static List<uint64_t> find_indices(F0 &&p, const List<uint64_t> &l) {
    return find_indices_aux(p, l, 0);
  }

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

  static List<uint64_t> remove_all(uint64_t x, const List<uint64_t> &l);
};
