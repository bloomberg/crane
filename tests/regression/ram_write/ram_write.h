#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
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
};

struct ListDef {
  template <typename A> static List<A> repeat(const A &x, uint64_t n);
  template <typename A> static A nth(uint64_t n, const List<A> &l, A default_);
};

struct RamWrite {
  template <typename A>
  static List<A> update_nth(uint64_t n, const A &x, const List<A> &l) {
    if (n == 0) {
      if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
        return List<A>::nil();
      } else {
        const auto &[_, xs] = std::get<typename List<A>::Cons>(l.v());
        return List<A>::cons(x, crane::shared_child(xs));
      }
    } else {
      uint64_t n_ = n - 1;
      if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
        return List<A>::nil();
      } else {
        const auto &[y, ys] = std::get<typename List<A>::Cons>(l.v());
        return List<A>::cons(y, update_nth<A>(n_, x, *ys));
      }
    }
  }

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

  struct state {
    List<uint64_t> state_regs;
    uint64_t state_acc;
    bool state_carry;
    uint64_t state_pc;
    List<uint64_t> state_stack;
    List<ram_bank> state_ram;
    ram_sel state_sel;
    List<uint64_t> state_rom;
  };

  [[gnu::used]] static inline const ram_reg empty_reg =
      ram_reg{ListDef::repeat<uint64_t>(UINT64_C(0), 16),
              ListDef::repeat<uint64_t>(UINT64_C(0), 4)};
  [[gnu::used]] static inline const ram_chip empty_chip =
      ram_chip{ListDef::repeat<ram_reg>(empty_reg, 4), UINT64_C(0)};
  [[gnu::used]] static inline const ram_bank empty_bank =
      ram_bank{ListDef::repeat<ram_chip>(empty_chip, 4)};
  static inline const List<ram_bank> empty_ram =
      ListDef::repeat<ram_bank>(empty_bank, 4);
  static inline const ram_sel default_sel =
      ram_sel{UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0)};
  static inline const state init_state =
      state{ListDef::repeat<uint64_t>(UINT64_C(0), 16), UINT64_C(0), false,
            UINT64_C(0), List<uint64_t>::nil(), empty_ram, default_sel,
            ListDef::repeat<uint64_t>(UINT64_C(0), 8)};
  static uint64_t get_main(const ram_reg &rg, uint64_t i);
  static ram_reg upd_main_in_reg(const ram_reg &rg, uint64_t i, uint64_t v);
  static ram_reg upd_stat_in_reg(const ram_reg &rg, uint64_t i, uint64_t v);
  static ram_reg get_regRAM(const ram_chip &ch, uint64_t r);
  static ram_chip upd_reg_in_chip(const ram_chip &ch, uint64_t r,
                                  const ram_reg &rg);
  static ram_chip get_chip(const ram_bank &bk, uint64_t c);
  static ram_bank upd_chip_in_bank(const ram_bank &bk, uint64_t c,
                                   const ram_chip &ch);
  static ram_bank get_bank_from_sys(const List<ram_bank> &sys, uint64_t b);
  static List<ram_bank> upd_bank_in_sys(const state &s, uint64_t b,
                                        const ram_bank &bk);
  static ram_bank current_bank(const state &s);
  static ram_chip current_chip(const state &s);
  static ram_reg current_reg(const state &s);
  static uint64_t ram_read_main(const state &s);
  static List<ram_bank> ram_write_main_sys(const state &s, uint64_t v);
  static List<ram_bank> ram_write_status_sys(const state &s, uint64_t idx,
                                             uint64_t v);
  static inline const uint64_t write_bank_count =
      ram_write_main_sys(init_state, 12).length();
};

template <typename A> List<A> ListDef::repeat(const A &x, uint64_t n) {
  if (n == 0) {
    return List<A>::nil();
  }
  uint64_t k = n - 1;
  return List<A>::cons(x, repeat<A>(x, k));
}

template <typename A> A ListDef::nth(uint64_t n, const List<A> &l, A default_) {
  if (n == 0) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    } else {
      const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
      return x;
    }
  } else {
    uint64_t m = n - 1;
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    } else {
      const auto &[_, l_] = std::get<typename List<A>::Cons>(l.v());
      return nth<A>(m, *l_, std::move(default_));
    }
  }
}
