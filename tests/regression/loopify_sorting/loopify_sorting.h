#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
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

/// Consolidated UNIQUE sorting algorithms and related operations.
struct LoopifySorting {
  template <typename A> static uint64_t len_impl(const List<A> &l) {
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

  static List<uint64_t> insert(uint64_t x, const List<uint64_t> &l);
  static List<uint64_t> insertion_sort(const List<uint64_t> &l);

  template <typename A>
  static std::pair<List<A>, List<A>> split(const List<A> &l) {
    // Explicit stack for the non-tail recursion of split.
    struct _call {
      const List<A> *l;
    };

    struct _after_split {
      A x;
      A y;
    };

    using _frame = std::variant<_call, _after_split>;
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
          const auto &[x, l0] = std::get<typename List<A>::Cons>(l.v());
          auto &&_sv0 = *l0;
          if (std::holds_alternative<typename List<A>::Nil>(_sv0.v())) {
            _result = std::make_pair(List<A>::cons(x, List<A>::nil()),
                                     List<A>::nil());
          } else {
            const auto &[y, rest] = std::get<typename List<A>::Cons>(_sv0.v());
            _stack.emplace_back(_after_split{x, y});
            _stack.emplace_back(_call{rest.get()});
          }
        }
      } else {
        auto [x, y] = std::move(std::get<_after_split>(_popped));
        _stack.pop_back();
        auto [l1, l2] = std::move(_result);
        _result = std::make_pair(List<A>::cons(std::move(x), std::move(l1)),
                                 List<A>::cons(std::move(y), std::move(l2)));
      }
    }
    return _result;
  }

  static List<uint64_t> merge_fuel(uint64_t fuel, const List<uint64_t> &l1,
                                   const List<uint64_t> &l2);
  static List<uint64_t> merge(const List<uint64_t> &l1,
                              const List<uint64_t> &l2);
  static List<uint64_t> merge_sort_fuel(uint64_t fuel, const List<uint64_t> &l);
  static List<uint64_t> merge_sort(const List<uint64_t> &l);
  static std::pair<List<uint64_t>, List<uint64_t>>
  partition(uint64_t pivot, const List<uint64_t> &l);
  static List<uint64_t> quicksort_fuel(uint64_t fuel, const List<uint64_t> &l);
  static List<uint64_t> quicksort(const List<uint64_t> &l);
  static bool is_sorted_aux(uint64_t prev, const List<uint64_t> &l);
  static bool is_sorted(const List<uint64_t> &l);

  /// `merge_by cmp` merges with custom comparator.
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
        auto _value = List<uint64_t>::nil();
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
          if (cmp(x, y)) {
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
    return merge_by_fuel(len_impl<uint64_t>(l1) + len_impl<uint64_t>(l2), cmp,
                         l1, l2);
  }

  /// LoopifySorting::remove_duplicates removes consecutive duplicates from
  /// sorted list.
  static List<uint64_t> remove_duplicates(const List<uint64_t> &l);
  /// LoopifySorting::uniq_sorted variant that preserves order.
  static List<uint64_t> uniq_sorted_aux(uint64_t prev, bool seen,
                                        const List<uint64_t> &l);
  static List<uint64_t> uniq_sorted(const List<uint64_t> &l);
};
