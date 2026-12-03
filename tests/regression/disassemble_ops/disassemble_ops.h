#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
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

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

struct ListDef {
  template <typename A> static List<A> repeat(const A &x, uint64_t n);
};

struct DisassembleOps {
  struct instruction {
    // TYPES
    struct NOP {};

    struct NOP2 {};

    struct LDM {
      uint64_t a0;
    };

    struct LDM2 {
      uint64_t a0;
    };

    using variant_t = std::variant<NOP, NOP2, LDM, LDM2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instruction() {}

    explicit instruction(NOP _v) : v_(_v) {}

    explicit instruction(NOP2 _v) : v_(_v) {}

    explicit instruction(LDM _v) : v_(std::move(_v)) {}

    explicit instruction(LDM2 _v) : v_(std::move(_v)) {}

    static instruction nop() { return instruction(NOP{}); }

    static instruction nop2() { return instruction(NOP2{}); }

    static instruction ldm(uint64_t a0) { return instruction(LDM{a0}); }

    static instruction ldm2(uint64_t a0) { return instruction(LDM2{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &>
  static P instruction_rect(P nOP, P nOP2, F &&lDM, G &&lDM2,
                            const instruction &i) {
    if (std::holds_alternative<instruction::NOP>(i.v())) {
      return nOP;
    } else if (std::holds_alternative<instruction::NOP2>(i.v())) {
      return nOP2;
    } else if (std::holds_alternative<instruction::LDM>(i.v())) {
      const auto &[n] = std::get<instruction::LDM>(i.v());
      return lDM(n);
    } else {
      const auto &[n] = std::get<instruction::LDM2>(i.v());
      return lDM2(n);
    }
  }

  template <typename P, typename F, typename G>
  static P instruction_rec(P nOP, P nOP2, F &&lDM, G &&lDM2,
                           const instruction &i) {
    return instruction_rect<P>(std::move(nOP), std::move(nOP2), lDM, lDM2, i);
  }

  static instruction decode1(uint64_t b1, uint64_t b2);
  static List<uint64_t> drop_(uint64_t n, const List<uint64_t> &l);
  static std::optional<std::pair<instruction, uint64_t>>
  disassemble1(const List<uint64_t> &rom0, uint64_t addr);
  static inline const uint64_t test_disassemble_drop_window = []() -> uint64_t {
    auto _cs = disassemble1(List<uint64_t>::of({1, 2, 3, 4, 5}), 1);
    if (_cs.has_value()) {
      const std::pair<instruction, uint64_t> &p = *_cs;
      const auto &[_, next] = p;
      return next;
    } else {
      return 0;
    }
  }();
  static instruction decode2(uint64_t b1, uint64_t b2);

  template <typename A> static List<A> drop(uint64_t n, const List<A> &l) {
    if (n == 0) {
      return l;
    }
    uint64_t n_ = n - 1;
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return List<A>::nil();
    }
    const auto &[_, l_] = std::get<typename List<A>::Cons>(l.v());
    return drop<A>(n_, *l_);
  }

  static std::optional<std::pair<instruction, uint64_t>>
  disassemble2(const List<uint64_t> &rom0, uint64_t addr);
  static inline const uint64_t test_disassemble_next_address =
      []() -> uint64_t {
        auto _cs = disassemble2(List<uint64_t>::of({0, 7, 9, 11}), 0);
        if (_cs.has_value()) {
          const std::pair<instruction, uint64_t> &p = *_cs;
          const auto &[_, next] = p;
          return next;
        } else {
          return 0;
        }
      }();
  static instruction decode3(uint64_t b1, uint64_t b2);
  static std::optional<std::pair<instruction, uint64_t>>
  disassemble3(const List<uint64_t> &rom0, uint64_t addr);

  template <typename A> static bool is_none(const std::optional<A> &o) {
    return !o.has_value();
  }

  static inline const bool test_disassemble_short_rom_none =
      is_none<std::pair<instruction, uint64_t>>(
          disassemble3(List<uint64_t>::cons(9, List<uint64_t>::nil()), 0));
  static instruction decode4(uint64_t b1, uint64_t b2);
  static std::optional<std::pair<instruction, uint64_t>>
  disassemble4(const List<uint64_t> &rom0, uint64_t addr);

  struct state {
    List<uint64_t> regs;
    List<uint64_t> rom;
  };

  static inline const state init_state = state{
      ListDef::repeat<uint64_t>(0, 16), ListDef::repeat<uint64_t>(0, 4096)};
  static inline const uint64_t test_decode_disassemble_1 = []() -> uint64_t {
    auto _cs = disassemble4(List<uint64_t>::of({0, 7, 9, 11}), 0);
    if (_cs.has_value()) {
      const std::pair<instruction, uint64_t> &p = *_cs;
      const auto &[_, next] = p;
      return next;
    } else {
      return 0;
    }
  }();
  static inline const uint64_t test_decode_disassemble_2 = []() -> uint64_t {
    auto _cs = disassemble4(List<uint64_t>::of({0, 7, 9, 11}), 0);
    if (_cs.has_value()) {
      const std::pair<instruction, uint64_t> &p = *_cs;
      const auto &[_, next] = p;
      return next;
    } else {
      return 0;
    }
  }();
  static inline const uint64_t test_init_state_regs = init_state.regs.length();
  static inline const uint64_t test_init_state_rom = init_state.rom.length();
  static inline const std::pair<
      std::pair<
          std::pair<std::pair<std::pair<std::pair<uint64_t, uint64_t>, bool>,
                              uint64_t>,
                    uint64_t>,
          uint64_t>,
      uint64_t> t = std::make_pair(
      std::make_pair(
          std::make_pair(
              std::make_pair(
                  std::make_pair(std::make_pair(test_disassemble_drop_window,
                                                test_disassemble_next_address),
                                 test_disassemble_short_rom_none),
                  test_decode_disassemble_1),
              test_decode_disassemble_2),
          test_init_state_regs),
      test_init_state_rom);
};

template <typename A> List<A> ListDef::repeat(const A &x, uint64_t n) {
  if (n == 0) {
    return List<A>::nil();
  }
  uint64_t k = n - 1;
  return List<A>::cons(x, repeat<A>(x, k));
}
