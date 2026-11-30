#pragma once
/// @file

#include "crane_fn.h"
#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;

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
};

struct Bag {
  /// A polymorphic inductive at namespace scope. <tt>Bag\.v</tt> declares a
  /// file-level
  /// module of the same name, so the wrapper this is written under holds that
  /// module's declarations beside it and is not written as one struct with it:
  /// the datatype keeps its own name underneath, and is spelled `Bag::bag` from
  /// outside.
  template <typename A> struct bag {
    // TYPES
    struct Empty {};

    struct Add {
      A a0;
      std::shared_ptr<typename Bag::template bag<A>> a1;
    };

    using variant_t = std::variant<Empty, Add>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    bag() {}

    explicit bag(Empty _v) : v_(_v) {}

    explicit bag(Add _v) : v_(std::move(_v)) {}

    template <typename CraneU>
    bag(const typename Bag::template bag<CraneU> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<
                    typename Bag::template bag<CraneU>::Empty>(_other.v())) {
              return Empty{};
            } else {
              const auto &[a0, a1] =
                  std::get<typename Bag::template bag<CraneU>::Add>(_other.v());
              return Add{
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const CraneU &>) {
                      return crane_convert<A>(a0);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  (a1 ? std::make_shared<typename Bag::template bag<A>>(
                            crane_convert<typename Bag::template bag<A>>(*a1))
                      : nullptr)};
            }
          }()) {}

    static typename Bag::template bag<A> empty() {
      return typename Bag::template bag<A>(Empty{});
    }

    static typename Bag::template bag<A>
    add(A a0, crane::shared_child_slot<typename Bag::template bag<A>> a1) {
      return typename Bag::template bag<A>(Add{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~bag() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next =
          [&](variant_t &_v) -> std::shared_ptr<typename Bag::template bag<A>> {
            if (auto *_alt = std::get_if<Add>(&_v)) {
              if (_alt->a1 && _alt->a1.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                return std::move(_alt->a1);
              }
            }
            return nullptr;
          };
      std::shared_ptr<typename Bag::template bag<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    bag(const bag &) = default;
    bag &operator=(const bag &) = default;
    bag(bag &&) = default;
    bag &operator=(bag &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// This file's name begins with the inductive's, so its functions are
    /// candidates to become methods of `bag`'s struct. @p p is a function,
    /// which
    /// is what gives the method a template parameter of its own -- one the
    /// struct
    /// does not have, so the definition needs two `template` heads rather than
    /// one
    /// flattened list. The body names <tt>Tally\.bump</tt>, which forces the
    /// definition
    /// out of the struct.
    template <typename F0> Nat countIf(F0 &&p) const;
  };

  /// Named after the inductive, and file-level, so its declarations are written
  /// in the wrapper struct the inductive is written under -- the collision that
  /// keeps the two names apart.
  ///
  /// Nothing here takes a `bag`, so nothing here is promoted onto the datatype
  /// and everything stays beside it in the wrapper. <tt>Use\.v</tt> has to name
  /// this,
  /// though: a declaration nothing reaches is never emitted, and a wrapper
  /// whose
  /// only child is the datatype is written as one struct with it -- which is
  /// the
  /// other branch, and one that also compiles, out-lines, and takes two
  /// template
  /// heads.  What distinguishes them is that
  ///
  /// grep -o '\\bBag::`a-zA-Z_``A-Za-z_0-9`*' nested_owner_two_template_heads.h
  ///
  /// names something besides `Bag::bag`.
  static inline const Nat depth_limit =
      Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))))));
};

struct PeanoNat {
  static bool eqb(const Nat &n, const Nat &m);
  static bool even(const Nat &n);
  static bool odd(const Nat &n);
};

struct Tally {
  /// The back edge: a by-value `bag nat` field, so this struct needs `bag`
  /// complete and cannot be moved in front of it.
  struct held {
    Bag::bag<Nat> unhold;
  };

  /// No `bag` argument, so it stays here rather than being promoted onto the
  /// datatype, and a method body naming it names a struct still to come.
  static Nat bump(const Nat &n);
};

Bag::bag<Nat> roundtrip(Bag::bag<Nat> b);
bool count_odd_is(const Bag::bag<Nat> &b, const Nat &n);
const Nat limit = Bag::depth_limit;
Bag::bag<Nat> round(Bag::bag<Nat> x0_);

template <typename A>
template <typename F0> Nat Bag::bag<A>::countIf(F0 &&p) const {
  const typename Bag::template bag<A> *_self = this;

  // Explicit stack replaces the non-tail recursion of countIf: _call frames are
  // pending calls, _after frames resume a caller.
  struct _call {
    const typename Bag::template bag<A> *_self;
  };

  struct _after_countIf_in_true {};

  using _frame = std::variant<_call, _after_countIf_in_true>;
  Nat _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{_self});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto _f = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const typename Bag::template bag<A> *_self = _f._self;
      auto &&_sv = *_self;
      if (std::holds_alternative<typename Bag::bag<A>::Empty>(_sv.v())) {
        _result = Nat::o();
      } else {
        const auto &[a0, a1] = std::get<typename Bag::bag<A>::Add>(_sv.v());
        if (p(a0)) {
          _stack.emplace_back(_after_countIf_in_true{});
        }
        _stack.emplace_back(_call{crane_raw(a1)});
      }
    } else {
      auto _f = std::move(std::get<_after_countIf_in_true>(_popped));
      _stack.pop_back();
      _result = Tally::bump(std::move(_result));
    }
  }
  return _result;
}
