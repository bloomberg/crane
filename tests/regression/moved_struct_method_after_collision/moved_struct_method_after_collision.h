#pragma once
/// @file
/// The child module `List` collides with the `List` struct the standard
/// library's `list` is written as, so everything this file declares is written
/// inside the struct `MovedStructMethodAfterCollision`, and Shaped's concept at
/// the top of the file. The concept names shape, which moves out of the struct
/// ahead of the concept. Its method size calls Helpers::inc, a member of the
/// struct, which is not declared where shape now is: size is declared in shape
/// and defined after the struct, as a method of a struct at namespace scope
/// naming a module's struct is.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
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

struct Shape {
  // TYPES
  struct Circle {
    Nat r;
  };

  struct Square {
    Nat s;
    std::shared_ptr<Shape> t;
  };

  using variant_t = std::variant<Circle, Square>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Shape() {}

  explicit Shape(Circle _v) : v_(std::move(_v)) {}

  explicit Shape(Square _v) : v_(std::move(_v)) {}

  static Shape circle(Nat r) { return Shape(Circle{std::move(r)}); }

  static Shape square(Nat s, crane::shared_child_slot<Shape> t) {
    return Shape(Square{std::move(s), t.take()});
  }

  // MANIPULATORS
  ~Shape() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Shape> {
      if (auto *_alt = std::get_if<Square>(&_v)) {
        if (_alt->t && _alt->t.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->t);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Shape> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Shape(const Shape &) = default;
  Shape &operator=(const Shape &) = default;
  Shape(Shape &&) = default;
  Shape &operator=(Shape &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  Nat size() const;
};

template <typename I, typename A>
concept Shaped = requires {
  { I::shape_of(std::declval<A>()) } -> std::convertible_to<Shape>;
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
};

struct MovedStructMethodAfterCollision {
  struct Helpers {
    static Nat inc(const Nat &n);
  };

  using Shape = ::Shape;
  static Nat first(const List<Nat> &l);

  struct shaped_nat {
    static Shape shape_of(Nat n) { return Shape::square(n, Shape::circle(n)); }
  };

  static_assert(Shaped<shaped_nat, Nat>);
  static inline const Nat sz =
      MovedStructMethodAfterCollision::shaped_nat::shape_of(
          Nat::s(Nat::s(Nat::s(Nat::o()))))
          .size();
  static Nat head_or_zero(const List<Nat> &l);
};

inline Nat Shape::size() const {
  const Shape *_self = this;

  // Explicit stack for the non-tail recursion of size.
  struct _call {
    const Shape *_self;
  };

  struct _after_size {
    Nat s;
  };

  using _frame = std::variant<_call, _after_size>;
  Nat _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{_self});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [_self] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      auto &&_sv = *_self;
      if (std::holds_alternative<Shape::Circle>(_sv.v())) {
        const auto &[r] = std::get<Shape::Circle>(_sv.v());
        _result = MovedStructMethodAfterCollision::Helpers::inc(r);
      } else {
        const auto &[s, t] = std::get<Shape::Square>(_sv.v());
        _stack.emplace_back(_after_size{s});
        _stack.emplace_back(_call{t.get()});
      }
    } else {
      auto [s] = std::move(std::get<_after_size>(_popped));
      _stack.pop_back();
      _result = s.add(std::move(_result));
    }
  }
  return _result;
}
