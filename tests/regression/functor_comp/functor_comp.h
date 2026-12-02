#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }

  List<A> rev() const {
    const List<A> *_self = this;

    // Explicit stack for the non-tail recursion of rev.
    struct _call {
      const List<A> *_self;
    };

    struct _after_rev {
      A x;
    };

    using _frame = std::variant<_call, _after_rev>;
    List<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = List<A>::nil();
        } else {
          const auto &[x, l_] = std::get<typename List<A>::Cons>(_sv.v());
          _stack.emplace_back(_after_rev{x});
          _stack.emplace_back(_call{l_.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_rev>(_popped));
        _stack.pop_back();
        _result = _result.app(List<A>::cons(x, List<A>::nil()));
      }
    }
    return _result;
  }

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

template <typename M>
concept CONTAINER = requires {
  typename M::t;
  requires (requires {
    {
      M::empty
    }
    -> std::convertible_to<typename M::t>;
  } || requires {
    {
      M::empty()
    }
    -> std::convertible_to<typename M::t>;
  });
  {
    M::push(std::declval<uint64_t>(), std::declval<typename M::t>())
  } -> std::same_as<typename M::t>;
  {
    M::pop(std::declval<typename M::t>())
  } -> std::same_as<std::optional<std::pair<uint64_t, typename M::t>>>;
  { M::size(std::declval<typename M::t>()) } -> std::same_as<uint64_t>;
};

struct FunctorComp {
  struct Stack {
    using t = List<uint64_t>;
    static inline const t empty = List<uint64_t>::nil();
    static t push(uint64_t x, const List<uint64_t> &s);
    static std::optional<std::pair<uint64_t, t>> pop(const List<uint64_t> &s);
    static uint64_t size(const t &x);
  };

  struct Queue {
    using t = std::pair<List<uint64_t>, List<uint64_t>>;
    static inline const t empty =
        std::make_pair(List<uint64_t>::nil(), List<uint64_t>::nil());
    static t push(uint64_t x, std::pair<List<uint64_t>, List<uint64_t>> q);
    static std::optional<std::pair<uint64_t, t>>
    pop(std::pair<List<uint64_t>, List<uint64_t>> q);
    static uint64_t size(const std::pair<List<uint64_t>, List<uint64_t>> &q);
  };

  template <CONTAINER C> struct ContainerOps {
    static typename C::t push_list(const List<uint64_t> &l, typename C::t c) {
      return l.template fold_left<typename C::t>(
          [](typename C::t acc, uint64_t x) {
            return C::push(x, std::move(acc));
          },
          std::move(c));
    }

    static List<uint64_t> to_list(typename C::t c) {
      uint64_t _arg0 = C::size(c);
      const List<uint64_t> &acc = List<uint64_t>::nil();
      // Tail recursion as a loop.
      typename C::t cur_c0 = std::move(c);
      List<uint64_t> cur_acc = acc;
      uint64_t cur_fuel = _arg0;
      while (cur_fuel != 0) {
        uint64_t f = cur_fuel - 1;
        auto _cs = C::pop(cur_c0);
        if (_cs.has_value()) {
          const std::pair<uint64_t, typename C::t> &p = *_cs;
          const auto &[x, c_] = p;
          cur_c0 = c_;
          cur_acc = List<uint64_t>::cons(x, std::move(cur_acc));
          cur_fuel = f;
        } else {
          return cur_acc.rev();
        }
      }
      return cur_acc.rev();
    }
  };

  using StackOps = ContainerOps<Stack>;
  using QueueOps = ContainerOps<Queue>;
  static inline const List<uint64_t> test_stack =
      StackOps::to_list(StackOps::push_list(
          List<uint64_t>::cons(
              UINT64_C(1),
              List<uint64_t>::cons(
                  UINT64_C(2),
                  List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil()))),
          Stack::empty));
  static inline const List<uint64_t> test_queue =
      QueueOps::to_list(QueueOps::push_list(
          List<uint64_t>::cons(
              UINT64_C(1),
              List<uint64_t>::cons(
                  UINT64_C(2),
                  List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil()))),
          Queue::empty));
  static inline const uint64_t test_stack_size =
      Stack::size(StackOps::push_list(
          List<uint64_t>::cons(
              UINT64_C(10),
              List<uint64_t>::cons(
                  UINT64_C(20),
                  List<uint64_t>::cons(UINT64_C(30), List<uint64_t>::nil()))),
          Stack::empty));
  static inline const uint64_t test_queue_size =
      Queue::size(QueueOps::push_list(
          List<uint64_t>::cons(
              UINT64_C(10),
              List<uint64_t>::cons(
                  UINT64_C(20),
                  List<uint64_t>::cons(UINT64_C(30), List<uint64_t>::nil()))),
          Queue::empty));
};
