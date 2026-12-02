#pragma once
/// @file
/// A record's field whose type is an alias of a function type, applied. The
/// field is a data member of the alias's type -- `pred<Nat>` is
/// `crane::fn<bool(Nat)>` -- so it is called with as many arguments as that
/// function takes. The call read the field's arity off the alias, which is no
/// arrow, called it with none and applied the result: `h.run()(n)`.

#include "crane_fn.h"
#include <atomic>
#include <memory>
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

  bool eqb(const Nat &m) const {
    // Tail recursion as a loop.
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return true;
        } else {
          return false;
        }
      } else {
        const auto &[n_] = std::get<Nat::S>(_sv.v());
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return false;
        } else {
          const auto &[m_] = std::get<Nat::S>(cur_m->v());
          cur = n_.get();
          cur_m = m_.get();
        }
      }
    }
  }
};

struct RecordFieldFunctionAlias {
  template <typename A> using pred = crane::fn<bool(A)>;
  template <typename A> using rel = crane::fn<bool(A, A)>;

  struct holder {
    pred<Nat> run;
    rel<Nat> same;
  };

  static bool apply_run(const holder &h0, const Nat &n);
  static bool apply_same(const holder &h0, const Nat &a, const Nat &b);

  struct Box {
    pred<Nat> test;
    Nat size;
  };

  static bool apply_test(const Box &b, const Nat &n);
  static inline const holder h = holder{
      [](const Nat &n) { return n.eqb(Nat::o()); },
      [](const Nat &_x0, const Nat &_x1) { return _x0.eqb(_x1); }};
  static inline const bool t1 = apply_run(h, Nat::o());
  static inline const bool t2 =
      apply_same(h, Nat::s(Nat::s(Nat::o())), Nat::s(Nat::s(Nat::o())));
  static inline const bool t3 = apply_test(
      Box{
          [](const Nat &n) { return n.eqb(Nat::s(Nat::o())); },
          Nat::s(Nat::o())},
      Nat::o());
};
