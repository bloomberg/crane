#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <utility>
#include <variant>

struct Bool {
  static bool eqb(bool b1, bool b2);
};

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
  template <typename A> static A nth(uint64_t n, const List<A> &l, A default_);
};

struct PromOps {
  static bool nat_list_eqb(const List<uint64_t> &xs, const List<uint64_t> &ys);

  template <typename A>
  static List<A> update_nth(uint64_t n, const A &x, const List<A> &l) {
    if (n == 0) {
      if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
        return List<A>::nil();
      }
      const auto &[_, xs] = std::get<typename List<A>::Cons>(l.v());
      return List<A>::cons(x, crane::shared_child(xs));
    } else {
      uint64_t n_ = n - 1;
      if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
        return List<A>::nil();
      }
      const auto &[y, ys] = std::get<typename List<A>::Cons>(l.v());
      return List<A>::cons(y, update_nth<A>(n_, x, *ys));
    }
  }

  struct state1 {
    uint64_t prom_data1;
    bool prom_enable1;
  };

  static uint64_t prom_data_or_zero(const state1 &s);
  static inline const uint64_t test1 = prom_data_or_zero(state1{77, false});

  struct state2 {
    uint64_t acc2;
    uint64_t prom_addr2;
    uint64_t prom_data2;
    bool prom_enable2;
  };

  static uint64_t flagged_sum(const state2 &s);
  static inline const uint64_t test2 = flagged_sum(state2{3, 12, 77, false});

  struct state3 {
    uint64_t acc3;
    List<uint64_t> regs3;
    bool carry3;
    uint64_t pc3;
    List<uint64_t> stack3;
    List<uint64_t> ram_sys3;
    uint64_t cur_bank3;
    uint64_t sel_ram3;
    List<uint64_t> rom_ports3;
    uint64_t sel_rom3;
    List<uint64_t> rom3;
    bool test_pin3;
    uint64_t prom_addr3;
    uint64_t prom_data3;
    bool prom_enable3;
  };

  static state3 set_prom_params3(const state3 &s, uint64_t addr, uint64_t data,
                                 bool enable);
  static inline const uint64_t test3 = []() {
    state3 s = state3{
        1,
        List<uint64_t>::cons(2, List<uint64_t>::cons(3, List<uint64_t>::nil())),
        false, 4, List<uint64_t>::cons(5, List<uint64_t>::nil()),
        List<uint64_t>::cons(6, List<uint64_t>::nil()), 0, 0,
        List<uint64_t>::cons(7, List<uint64_t>::nil()), 0,
        List<uint64_t>::cons(8, List<uint64_t>::cons(9, List<uint64_t>::nil())),
        true, 0, 0, false};
    state3 s_ = set_prom_params3(s, 21, 144, true);
    return s_.prom_addr3 + (s_.prom_enable3 ? s_.prom_data3 : 0) +
           s_.regs3.length();
  }();
  static inline const uint64_t test4 = []() {
    state3 s = state3{
        1,
        List<uint64_t>::cons(2, List<uint64_t>::cons(3, List<uint64_t>::nil())),
        false, 4, List<uint64_t>::cons(5, List<uint64_t>::nil()),
        List<uint64_t>::cons(6, List<uint64_t>::nil()), 0, 0,
        List<uint64_t>::cons(7, List<uint64_t>::nil()), 0,
        List<uint64_t>::cons(8, List<uint64_t>::cons(9, List<uint64_t>::nil())),
        true, 0, 0, false};
    state3 s_ = set_prom_params3(s, 21, 144, true);
    return s_.prom_addr3 + (s_.prom_enable3 ? s_.prom_data3 : 0) +
           s_.regs3.length();
  }();

  struct state5 {
    uint64_t acc5;
    List<uint64_t> regs5;
    List<uint64_t> rom5;
    uint64_t prom_addr5;
    uint64_t prom_data5;
    bool prom_enable5;
  };

  static state5 set_prom_params5(const state5 &s, uint64_t addr, uint64_t data,
                                 bool enable);
  static inline const uint64_t test5 = []() {
    state5 s = state5{3, List<uint64_t>::cons(
                             1, List<uint64_t>::cons(2, List<uint64_t>::nil())),
                      List<uint64_t>::of({9, 8, 7}), 0, 0, false};
    state5 s_ = set_prom_params5(s, 23, 77, true);
    return s_.acc5 + s_.prom_addr5 + (s_.prom_enable5 ? s_.prom_data5 : 0);
  }();

  struct state6 {
    List<uint64_t> rom6;
    uint64_t prom_addr6;
    uint64_t prom_data6;
    bool prom_enable6;
  };

  static state6 set_prom_params6(const state6 &s, uint64_t addr, uint64_t data,
                                 bool enable);
  static inline const state6 sample6 =
      state6{List<uint64_t>::of({10, 11, 12, 13}), 0, 0, false};
  static inline const bool test6 =
      Bool::eqb(set_prom_params6(sample6, 2, 99, true).prom_enable6, true);

  struct state7 {
    List<uint64_t> regs7;
    List<uint64_t> ram_sys7;
    uint64_t prom_addr7;
    uint64_t prom_data7;
    bool prom_enable7;
  };

  static state7 set_prom_params7(const state7 &s, uint64_t addr, uint64_t data,
                                 bool enable);
  static inline const state7 sample7 =
      state7{List<uint64_t>::of({1, 2, 3}), List<uint64_t>::of({9, 8, 7}), 0, 0,
             false};
  static inline const bool test7 = nat_list_eqb(
      set_prom_params7(sample7, 12, 99, true).ram_sys7, sample7.ram_sys7);

  struct state8 {
    List<uint64_t> regs8;
    List<uint64_t> ram_sys8;
    uint64_t prom_addr8;
    uint64_t prom_data8;
    bool prom_enable8;
  };

  static state8 set_prom_params8(const state8 &s, uint64_t addr, uint64_t data,
                                 bool enable);
  static inline const state8 sample8 = state8{
      List<uint64_t>::of({1, 2, 3}),
      List<uint64_t>::cons(9, List<uint64_t>::cons(8, List<uint64_t>::nil())),
      0, 0, false};
  static inline const bool test8 = nat_list_eqb(
      set_prom_params8(sample8, 12, 99, true).regs8, sample8.regs8);

  struct state9 {
    List<uint64_t> rom9;
    uint64_t prom_addr9;
    uint64_t prom_data9;
    bool prom_enable9;
  };

  static state9 set_prom_params9(const state9 &s, uint64_t addr, uint64_t data,
                                 bool enable);
  static inline const state9 sample9 =
      state9{List<uint64_t>::of({10, 11, 12, 13}), 0, 0, false};
  static inline const bool test9 =
      set_prom_params9(sample9, 12, 99, true).rom9.length() ==
      sample9.rom9.length();

  struct state10 {
    List<uint64_t> regs10;
    List<uint64_t> rom10;
    uint64_t acc10;
    uint64_t pc10;
    List<uint64_t> stack10;
    uint64_t cur_bank10;
    List<uint64_t> rom_ports10;
    uint64_t sel_rom10;
    uint64_t prom_addr10;
    uint64_t prom_data10;
    bool prom_enable10;
  };

  static state10 set_prom_params10(const state10 &s, uint64_t addr,
                                   uint64_t data, bool enable);
  static state10 execute_wpm10(const state10 &s);
  static inline const state10 sample10 = state10{
      List<uint64_t>::of({1, 2, 3, 4}),
      List<uint64_t>::of({10, 11, 12, 13, 14, 15, 16, 17}), 7, 1025,
      List<uint64_t>::cons(7, List<uint64_t>::cons(9, List<uint64_t>::nil())),
      2, List<uint64_t>::of({3, 4, 5, 6}), 5, 0, 0, false};
  static inline const bool check_pc_bound = []() {
    state10 after = execute_wpm10(set_prom_params10(sample10, 3, 99, true));
    return after.pc10 < 4096;
  }();
  static inline const bool check_acc_bound = []() {
    state10 after = execute_wpm10(set_prom_params10(sample10, 3, 99, true));
    return after.acc10 < 16;
  }();
  static inline const bool check_bank_bound = []() {
    state10 after = execute_wpm10(set_prom_params10(sample10, 3, 99, true));
    return after.cur_bank10 < 8;
  }();
  static inline const bool check_regs_length = []() {
    state10 after = execute_wpm10(set_prom_params10(sample10, 3, 99, true));
    return std::move(after).regs10.length() == UINT64_C(4);
  }();
  static inline const bool check_rom_ports_length = []() {
    state10 after = execute_wpm10(set_prom_params10(sample10, 3, 99, true));
    return std::move(after).rom_ports10.length() == UINT64_C(4);
  }();
  static inline const bool check_sel_rom_bound = []() {
    state10 after = execute_wpm10(set_prom_params10(sample10, 3, 99, true));
    return after.sel_rom10 < 16;
  }();
  static inline const bool check_stack_length = []() {
    state10 after = execute_wpm10(set_prom_params10(sample10, 3, 99, true));
    return std::move(after).stack10.length() <= UINT64_C(3);
  }();
  static inline const bool check_prom_addr_bound = []() {
    state10 after = execute_wpm10(set_prom_params10(sample10, 2048, 99, true));
    return after.prom_addr10 < 4096;
  }();
  static inline const bool check_prom_data_bound = []() {
    state10 after = execute_wpm10(set_prom_params10(sample10, 3, 155, true));
    return after.prom_data10 < 256;
  }();
  static inline const bool check_rom_length = []() {
    state10 after = execute_wpm10(set_prom_params10(sample10, 3, 99, true));
    return std::move(after).rom10.length() == UINT64_C(8);
  }();
  static inline const bool test10 =
      check_pc_bound && check_acc_bound && check_bank_bound &&
      check_regs_length && check_rom_ports_length && check_sel_rom_bound &&
      check_stack_length && check_prom_addr_bound && check_prom_data_bound &&
      check_rom_length;

  struct state11 {
    List<uint64_t> rom11;
    uint64_t prom_addr11;
    uint64_t prom_data11;
    bool prom_enable11;
  };

  static state11 execute_wpm11(const state11 &s);
  static inline const state11 sample11 =
      state11{List<uint64_t>::of({0, 0, 0}), 1, 9, true};
  static inline const uint64_t test11 =
      ListDef::nth<uint64_t>(1, execute_wpm11(sample11).rom11, 0);
  static inline const std::pair<
      std::pair<
          std::pair<
              std::pair<
                  std::pair<
                      std::pair<
                          std::pair<
                              std::pair<std::pair<std::pair<uint64_t, uint64_t>,
                                                  uint64_t>,
                                        uint64_t>,
                              uint64_t>,
                          bool>,
                      bool>,
                  bool>,
              bool>,
          bool>,
      uint64_t> t = std::make_pair(
      std::make_pair(
          std::make_pair(
              std::make_pair(
                  std::make_pair(
                      std::make_pair(
                          std::make_pair(
                              std::make_pair(
                                  std::make_pair(std::make_pair(test1, test2),
                                                 test3),
                                  test4),
                              test5),
                          test6),
                      test7),
                  test8),
              test9),
          test10),
      test11);
};

template <typename A> A ListDef::nth(uint64_t n, const List<A> &l, A default_) {
  if (n == 0) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    }
    const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
    return x;
  } else {
    uint64_t m = n - 1;
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    }
    const auto &[_, l_] = std::get<typename List<A>::Cons>(l.v());
    return nth<A>(m, *l_, std::move(default_));
  }
}
