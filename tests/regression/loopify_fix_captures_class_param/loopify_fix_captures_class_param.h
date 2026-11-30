#pragma once
/// @file
/// Crane bug (extraction anomaly): under `Set Crane Loopify`, a function
/// parameterised by a class whose body let-binds a local `fix` calling back
/// into it failed with <tt>Anomaly "Uncaught exception Failure("nth")\."</tt>.
///
/// The local fixpoint is adopted as a second entry of the function's
/// machine.  Its captures are carried in the entry's frame, and it named the
/// class dictionary's template parameter (`_tcI0`, mentioned by the call
/// <tt>_tcI0::size(\.\.\.)</tt>) as one. No type is known for that name, so the
/// adoption was abandoned -- after the calls into the fixpoint had already
/// been routed to entry 1, which an abandoned adoption never registers.
///
/// Reduced from Vellvm, <tt>Semantics/MemoryBytes\.v:112</tt>
/// (`dvalue_extract_byte`, in a section over the memory parameters, with
/// two local `fix loop`s calling it back).

#include "crane_fn.h"
#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct Nat;
template <typename A> struct List;

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O.
/// Numbers in nat can be denoted using a decimal notation;
/// e.g. `3%nat` abbreviates `S (S (S O))`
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

  bool ltb(const Nat &m) const {
    return Nat::s(crane::shared_child(this)).leb(m);
  }

  bool leb(const Nat &m) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const Nat *_loop_self = this;
    const Nat *_loop_m = &m;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        return true;
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return false;
        } else {
          const auto &[a00] = std::get<typename Nat::S>(_loop_m->v());
          _loop_self = crane_raw(a0);
          _loop_m = crane_raw(a00);
        }
      }
    }
  }

  /// Truncated subtraction: `n-m` is `0` if `n<=m`
  Nat sub(const Nat &m) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const Nat *_loop_self = this;
    const Nat *_loop_m = &m;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        return *_loop_self;
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return *_loop_self;
        } else {
          const auto &[a00] = std::get<typename Nat::S>(_loop_m->v());
          _loop_self = crane_raw(a0);
          _loop_m = crane_raw(a00);
        }
      }
    }
  }

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        auto _cell = typename Nat::S(nullptr);
        Nat &_node =
            (_write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename Nat::S>(_node.v_mut()).a0;
        _loop_self = crane_raw(a0);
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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
          }
        }()) {}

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

template <typename I>
concept Sized = requires {
  { I::size(std::declval<Nat>()) } -> std::convertible_to<Nat>;
};

struct LoopifyFixCapturesClassParam {
  struct tree {
    // TYPES
    struct Leaf {
      Nat n;
    };

    struct Node {
      std::shared_ptr<List<tree>> ts;
    };

    using variant_t = std::variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(std::move(_v)) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree leaf(Nat n) { return tree(Leaf{std::move(n)}); }

    static tree node(List<tree> ts) {
      return tree(Node{std::make_shared<List<tree>>(std::move(ts))});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->ts && _alt->ts.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->ts.get();
            while (std::holds_alternative<typename List<tree>::Cons>(_lp->v())) {
              auto &_lc = std::get<typename List<tree>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<tree>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
              } else {
                break;
              }
            }
            _alt->ts.reset();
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

    tree(const tree &) = default;
    tree &operator=(const tree &) = default;
    tree(tree &&) = default;
    tree &operator=(tree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename F0, typename F1>
    requires std::is_invocable_r_v<T1, F0 &, const Nat &>
  static T1 tree_rect(F0 &&f0, F1 &&f1, const tree &t) {
    if (std::holds_alternative<typename tree::Leaf>(t.v())) {
      const auto &[n0] = std::get<typename tree::Leaf>(t.v());
      return f0(n0);
    } else {
      const auto &[ts0] = std::get<typename tree::Node>(t.v());
      return f1(*ts0);
    }
  }

  template <typename T1, typename F0, typename F1>
  static T1 tree_rec(F0 &&f0, F1 &&f1, const tree &t) {
    return tree_rect<T1>(f0, f1, t);
  }

  /// @tparam _tcI0 instance of class Sized
  template <Sized _tcI0> static std::optional<Nat> f(const tree &t, Nat i) {
    // Explicit stack replaces the non-tail recursion of f: _call frames are
    // pending calls, _after frames resume a caller.
    struct _call {
      Nat i;
      const tree *t;
    };

    struct _call_loop {
      Nat k;
      const List<tree> *ts;
    };

    using _frame = std::variant<_call, _call_loop>;
    std::optional<Nat> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{std::move(i), &t});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        Nat i = std::move(_f.i);
        const tree &t = *_f.t;
        if (std::holds_alternative<typename tree::Leaf>(t.v())) {
          const auto &[n0] = std::get<typename tree::Leaf>(t.v());
          _result = std::make_optional<Nat>(n0.add(std::move(i)));
        } else {
          const auto &[ts0] = std::get<typename tree::Node>(t.v());
          _stack.emplace_back(_call_loop{std::move(i), crane_raw(ts0)});
        }
      } else {
        auto _f = std::move(std::get<_call_loop>(_popped));
        _stack.pop_back();
        Nat k = std::move(_f.k);
        const List<tree> &ts = *_f.ts;
        if (std::holds_alternative<typename List<tree>::Nil>(ts.v())) {
          _result = std::optional<Nat>();
        } else {
          const auto &[a0, a1] = std::get<typename List<tree>::Cons>(ts.v());
          if (k.ltb(_tcI0::size(Nat::s(Nat::s(Nat::o()))))) {
            _stack.emplace_back(_call{std::move(k), &a0});
          } else {
            _stack.emplace_back(_call_loop{
                k.sub(_tcI0::size(Nat::s(Nat::s(Nat::o())))), crane_raw(a1)});
          }
        }
      }
    }
    return _result;
  }

  struct id_size {
    static Nat size(Nat n) { return n; }
  };

  static_assert(Sized<id_size>);
  static inline const std::optional<Nat> result =
      f<id_size>(tree::node(List<tree>::cons(
          tree::leaf(Nat::s(Nat::o())),
          List<tree>::cons(tree::node(List<tree>::cons(
              tree::leaf(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))),
              List<tree>::nil())),
                           List<tree>::nil()))),
                 Nat::s(Nat::s(Nat::s(Nat::o()))));
};
