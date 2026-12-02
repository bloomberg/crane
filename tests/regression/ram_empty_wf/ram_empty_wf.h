#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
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

struct ListDef {
  template <typename A> static List<A> repeat(const A &x, uint64_t n);
};

struct RamEmptyWf {
  struct ram_reg {
    List<uint64_t> reg_main;
    List<uint64_t> reg_status;
  };

  struct ram_chip {
    List<ram_reg> chip_regs;
    uint64_t chip_port;
  };

  struct ram_bank {
    List<ram_chip> bank_chips;
  };

  struct ram_sel {
    uint64_t sel_bank;
    uint64_t sel_chip;
    uint64_t sel_reg;
    uint64_t sel_char;
  };

  static inline const ram_reg empty_reg =
      ram_reg{ListDef::repeat<uint64_t>(UINT64_C(0), 16),
              ListDef::repeat<uint64_t>(UINT64_C(0), 4)};
  static inline const ram_chip empty_chip =
      ram_chip{ListDef::repeat<ram_reg>(empty_reg, 4), UINT64_C(0)};
  static inline const ram_bank empty_bank =
      ram_bank{ListDef::repeat<ram_chip>(empty_chip, 4)};
  static inline const List<ram_bank> empty_ram =
      ListDef::repeat<ram_bank>(empty_bank, 4);
  static inline const ram_sel default_sel =
      ram_sel{UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0)};
  static inline const uint64_t default_bank_idx = default_sel.sel_bank;
};

template <typename A> List<A> ListDef::repeat(const A &x, uint64_t n) {
  if (n == 0) {
    return List<A>::nil();
  }
  uint64_t k = n - 1;
  return List<A>::cons(x, repeat<A>(x, k));
}
