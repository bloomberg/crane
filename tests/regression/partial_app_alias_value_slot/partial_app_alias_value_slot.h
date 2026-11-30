#pragma once
/// @file

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <crane_itree.h>
#include <memory>
#include <utility>
#include <variant>

struct Nat;
template <typename iptr> struct Dval;
template <typename iptr> struct TopE;
struct natIPtr;
using iptr = crane::obj;
template <typename I>
concept IPtr = requires {
  typename I::iptr;
} && (requires {
  {
    I::zero_iptr()
  }
  -> std::convertible_to<typename I::iptr>;
} || requires {
  {
    I::zero_iptr
  }
  -> std::convertible_to<typename I::iptr>;
});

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

template <typename iptr> struct Dval {
  // DATA
  iptr i;

  // ACCESSORS
  Dval<iptr> clone() const { return {i}; }

  template <typename CraneU> operator Dval<CraneU>() const { return {i}; }

  // CREATORS
  static Dval<iptr> diptr(iptr i) { return {std::move(i)}; }
};

template <typename iptr> struct TopE {
  // DATA
  Dval<iptr> a0;

  // ACCESSORS
  TopE<iptr> clone() const { return {a0}; }

  template <typename CraneU> operator TopE<CraneU>() const { return {a0}; }

  // CREATORS
  static TopE<iptr> fail(Dval<iptr> a0) { return {std::move(a0)}; }
};

template <typename iptr, typename r> using Top = std::shared_ptr<ITree<r>>;

/// @tparam _tcI0 instance of class IPtr
template <IPtr _tcI0>
Top<typename _tcI0::iptr, Dval<typename _tcI0::iptr>> seed() {
  return itree_ret(Dval<typename _tcI0::iptr>::diptr(_tcI0::zero_iptr()));
}

struct natIPtr {
  using iptr = Nat;

  static Nat zero_iptr() { return Nat::o(); }
};

static_assert(IPtr<natIPtr>);

struct PartialAppAliasValueSlot {
  static inline const Top<typename natIPtr::iptr,
                          Dval<typename natIPtr::iptr>> go = seed<natIPtr>();
};
