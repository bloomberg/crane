#pragma once
/// @file
/// A method of a module's eponymous type, used as a function value by a
/// definition of that same module. The value is a function of the receiver, so
/// it is written as a forwarding lambda; `this->size()` would apply the method
/// instead of naming it, inside a static member function that has no `this`.
/// The second inductive keeps the module from being promoted to the type
/// itself, so `sizes` is defined out of line in the implementation.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in nat can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`
struct Nat {
  // TYPES
  struct O {};

  struct S {
    std::shared_ptr<Nat> a0;
  };

  using variant_t = std::variant<O, S>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Nat() {}

  explicit Nat(O _v) : v_(_v) {}

  explicit Nat(S _v) : v_(std::move(_v)) {}

  static Nat o() { return Nat(O{}); }

  static Nat s(crane::shared_child_slot<Nat> a0) { return Nat(S{a0.take()}); }

  // MANIPULATORS
  ~Nat() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat> {
      if (auto *_alt = std::get_if<S>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Nat> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Nat(const Nat &) = default;
  Nat &operator=(const Nat &) = default;
  Nat(Nat &&) = default;
  Nat &operator=(Nat &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[p] = std::get<Nat::S>(_sv.v());
        auto _cell = Nat::S(nullptr);
        Nat &_node =
            _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<Nat::S>(_node.v_mut()).a0;
        cur = p.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const A &>
  List<T1> map(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<T1>::nil();
        (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l0] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<T1>::Cons(f(a), nullptr);
        List<T1> &_node =
            _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
        cur = l0.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct BareSelfMethodValue {
  struct bareSelfMethodValue {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<bareSelfMethodValue> a0;
      Nat a1;
      std::shared_ptr<bareSelfMethodValue> a2;
    };

    using variant_t = std::variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    bareSelfMethodValue() {}

    explicit bareSelfMethodValue(Leaf _v) : v_(_v) {}

    explicit bareSelfMethodValue(Node _v) : v_(std::move(_v)) {}

    static bareSelfMethodValue leaf() { return bareSelfMethodValue(Leaf{}); }

    static bareSelfMethodValue
    node(crane::shared_child_slot<bareSelfMethodValue> a0, Nat a1,
         crane::shared_child_slot<bareSelfMethodValue> a2) {
      return bareSelfMethodValue(Node{a0.take(), std::move(a1), a2.take()});
    }

    // MANIPULATORS
    ~bareSelfMethodValue() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<bareSelfMethodValue>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
          }
        }
      };
      _drain(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (_cur.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          _drain(_cur->v_mut());
        }
      }
    }

    bareSelfMethodValue(const bareSelfMethodValue &) = default;
    bareSelfMethodValue &operator=(const bareSelfMethodValue &) = default;
    bareSelfMethodValue(bareSelfMethodValue &&) = default;
    bareSelfMethodValue &operator=(bareSelfMethodValue &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F1>
    P bareSelfMethodValue_rect(P f, F1 &&f0) const {
      const bareSelfMethodValue *_self = this;

      // Explicit stack for the non-tail recursion of bareSelfMethodValue_rect.
      struct _call {
        const bareSelfMethodValue *_self;
      };

      struct _after_first_bareSelfMethodValue_rect {
        std::shared_ptr<bareSelfMethodValue> b0;
        Nat n;
        const bareSelfMethodValue *b1;
      };

      struct _after_second_bareSelfMethodValue_rect {
        std::shared_ptr<bareSelfMethodValue> b0;
        Nat n;
        const bareSelfMethodValue *b1;
        P bareSelfMethodValue_rect_result;
      };

      using _frame = std::variant<_call, _after_first_bareSelfMethodValue_rect,
                                  _after_second_bareSelfMethodValue_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<bareSelfMethodValue::Leaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[b0, n, b1] =
                std::get<bareSelfMethodValue::Node>(_sv.v());
            _stack.emplace_back(
                _after_first_bareSelfMethodValue_rect{b0, n, b1.get()});
            _stack.emplace_back(_call{b0.get()});
          }
        } else if (
                std::holds_alternative<_after_first_bareSelfMethodValue_rect>(
                    _popped)) {
          auto [b0, n, b1_ptr] = std::move(
              std::get<_after_first_bareSelfMethodValue_rect>(_popped));
          _stack.pop_back();
          const bareSelfMethodValue &b1 = *b1_ptr;
          _stack.emplace_back(_after_second_bareSelfMethodValue_rect{
              std::move(b0), std::move(n), &b1, std::move(_result)});
          _stack.emplace_back(_call{b1_ptr});
        } else {
          auto [b0, n, b1_ptr, bareSelfMethodValue_rect_result] = std::move(
              std::get<_after_second_bareSelfMethodValue_rect>(_popped));
          _stack.pop_back();
          const bareSelfMethodValue &b1 = *b1_ptr;
          _result = f0(*b0, std::move(bareSelfMethodValue_rect_result), n, b1,
                       std::move(_result));
        }
      }
      return _result;
    }

    template <typename P, typename F1>
    P bareSelfMethodValue_rec(P f, F1 &&f0) const {
      return this->template bareSelfMethodValue_rect<P>(std::move(f), f0);
    }

    Nat size() const {
      const bareSelfMethodValue *_self = this;

      // Explicit stack for the non-tail recursion of size.
      struct _call {
        const bareSelfMethodValue *_self;
      };

      struct _after_first_size {
        const bareSelfMethodValue *r;
      };

      struct _after_second_size {
        Nat size_result;
      };

      using _frame = std::variant<_call, _after_first_size, _after_second_size>;
      Nat _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<bareSelfMethodValue::Leaf>(_sv.v())) {
            _result = Nat::o();
          } else {
            const auto &[l, _, r] =
                std::get<bareSelfMethodValue::Node>(_sv.v());
            _stack.emplace_back(_after_first_size{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_size>(_popped)) {
          auto [r_ptr] = std::move(std::get<_after_first_size>(_popped));
          _stack.pop_back();
          const bareSelfMethodValue &r = *r_ptr;
          _stack.emplace_back(_after_second_size{std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [size_result] = std::move(std::get<_after_second_size>(_popped));
          _stack.pop_back();
          _result = Nat::s(size_result.add(std::move(_result)));
        }
      }
      return _result;
    }
  };

  enum class Colour { RED, BLACK };

  template <typename P> static P colour_rect(P f, P f0, Colour c) {
    switch (c) {
    case Colour::RED: {
      return f;
    }
    case Colour::BLACK: {
      return f0;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P colour_rec(P f, P f0, Colour c) {
    return colour_rect<P>(std::move(f), std::move(f0), c);
  }

  static List<Nat> sizes(const List<bareSelfMethodValue> &ts);
  static Nat total(const List<bareSelfMethodValue> &ts);
  static inline const Nat example = total(List<bareSelfMethodValue>::cons(
      bareSelfMethodValue::leaf(),
      List<bareSelfMethodValue>::cons(
          bareSelfMethodValue::node(bareSelfMethodValue::leaf(),
                                    Nat::s(Nat::o()),
                                    bareSelfMethodValue::leaf()),
          List<bareSelfMethodValue>::cons(
              bareSelfMethodValue::node(
                  bareSelfMethodValue::node(bareSelfMethodValue::leaf(),
                                            Nat::s(Nat::s(Nat::o())),
                                            bareSelfMethodValue::leaf()),
                  Nat::s(Nat::s(Nat::s(Nat::o()))),
                  bareSelfMethodValue::leaf()),
              List<bareSelfMethodValue>::nil()))));
};
