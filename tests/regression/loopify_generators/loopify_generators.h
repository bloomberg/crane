#pragma once
/// @file

#include "crane_fn.h"
#include "saturating.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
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

  template <typename U>
  explicit List(crane::source_node<List<U>> _node)
      : v_([&](const List<U> &_other) -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  List(const List<U> &_other) : List(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](List<A> &_to, const List<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename List<U>::Cons>(&_from.v())) {
            if (_src->l) {
              std::get<Cons>(_to.v_mut())
                  .l = std::make_shared<List<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Cons>(_to.v_mut()).l, _src->l);
            }
          }
        });
  }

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

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

/// Consolidated list generator functions.
struct LoopifyGenerators {
  /// `cycle n l` repeats the list n times: cycle 2 `1,2` -\> `1,2,1,2`.
  static List<uint64_t> cycle(uint64_t n, const List<uint64_t> &l);

  /// `iterate f n x` applies f repeatedly n times: iterate (+1) 3 5 -\>
  /// `5,6,7`.
  template <typename F>
  static List<uint64_t> iterate(F &&f, uint64_t n, uint64_t x) {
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
    }
    auto _value = List<uint64_t>::nil();
    (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  /// `zip_with f l1 l2` zips with a combining function.
  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, const uint64_t &,
                                   const uint64_t &>
  static List<uint64_t> zip_with(F &&f, const List<uint64_t> &l1,
                                 const List<uint64_t> &l2) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<uint64_t>> _root{};
    std::shared_ptr<List<uint64_t>> *_write = nullptr;
    const List<uint64_t> *cur_l2 = &l2;
    const List<uint64_t> *cur_l1 = &l1;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l1->v())) {
        auto _value = List<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l1->v());
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
        auto _value = List<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2->v());
      auto _cell = List<uint64_t>::Cons(f(x, y), nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l2 = ys.get();
      cur_l1 = xs.get();
    }
    return std::move(*_root);
  }

  /// `zip_longest l1 l2 default` zips, using default for missing elements.
  static List<std::pair<uint64_t, uint64_t>>
  zip_longest_aux(const List<uint64_t> &l1, const List<uint64_t> &l2,
                  uint64_t default_, uint64_t fuel);
  static uint64_t len_impl(const List<uint64_t> &l);
  static List<std::pair<uint64_t, uint64_t>>
  zip_longest(const List<uint64_t> &l1, const List<uint64_t> &l2,
              uint64_t default_);
  /// `build_list n` builds tree-like list structure: build_list(4) -\> `2,4,2`.
  static List<uint64_t> build_list_fuel(uint64_t fuel, uint64_t n);
  static List<uint64_t> build_list(uint64_t n);
  /// `take n l` returns first n elements.
  static List<uint64_t> take(uint64_t n, const List<uint64_t> &l);
  /// `repeat x n` creates list with n copies of x.
  static List<uint64_t> repeat(uint64_t x, uint64_t n);

  /// `unfold f n init` unfolds a list from seed value.
  template <typename F>
  static List<uint64_t> unfold_fuel(uint64_t fuel, F &&f, uint64_t n,
                                    uint64_t seed) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<uint64_t>> _root{};
    std::shared_ptr<List<uint64_t>> *_write = nullptr;
    while (true) {
      if (fuel == 0) {
        auto _value = List<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      uint64_t g = fuel - 1;
      if (n == 0) {
        auto _value = List<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      auto [val, next_seed] = f(seed);
      auto _cell = List<uint64_t>::Cons(val, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      seed = next_seed;
      n = crane::saturating_sub(n, UINT64_C(1));
      fuel = g;
      continue;
    }
    return std::move(*_root);
  }

  template <typename F>
  static List<uint64_t> unfold(F &&f, uint64_t n, uint64_t seed) {
    return unfold_fuel(100, f, n, seed);
  }

  /// `tabulate n f` generates `f 0, f 1, ..., f (n-1)` (same as init_list but
  /// different naming).
  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, uint64_t>
  static List<uint64_t> tabulate(uint64_t n, F &&f) {
    uint64_t i = n;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      uint64_t i;
    };

    struct _after_go {
      uint64_t i;
    };

    using _frame = std::variant<_call, _after_go>;
    List<uint64_t> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{i});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [i] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (i == 0) {
          _result = List<uint64_t>::nil();
        } else {
          uint64_t j = i - 1;
          _stack.emplace_back(_after_go{i});
          _stack.emplace_back(_call{j});
        }
      } else {
        auto [i] = std::move(std::get<_after_go>(_popped));
        _stack.pop_back();
        _result = List<uint64_t>::cons(f(crane::saturating_sub<uint64_t>(n, i)),
                                       std::move(_result));
      }
    }
    return _result;
  }

  /// Helper: replicate single element n times.
  static List<uint64_t> replicate_single(uint64_t x, uint64_t n);
  /// `replicate_each n l` replicates each element n times: replicate_each 2
  /// `1,2` -\> `1,1,2,2`.
  static List<uint64_t> replicate_each(uint64_t n, const List<uint64_t> &l);
};
