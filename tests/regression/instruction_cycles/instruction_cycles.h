#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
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

  /// find whether a boolean function is satisfied by all the elements of a
  /// list.
  template <typename F>
    requires std::is_invocable_r_v<bool, F &, A &>
  bool forallb(F &&f) const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_forallb {
      A a;
    };

    using _frame = std::variant<_call, _after_forallb>;
    bool _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = true;
        } else {
          const auto &[a, l0] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_forallb{a});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [a] = std::move(std::get<_after_forallb>(_popped));
        _stack.pop_back();
        _result = f(a) && _result;
      }
    }
    return _result;
  }
};

struct InstructionCycles {
  struct state1 {
    uint64_t acc1;
    bool carry1;
    bool test_pin1;
  };

  struct instruction1 {
    // TYPES
    struct JCN1 {
      uint64_t a0;
      uint64_t a1;
    };

    struct NOP1 {};

    using variant_t = std::variant<JCN1, NOP1>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instruction1() {}

    explicit instruction1(JCN1 _v) : v_(std::move(_v)) {}

    explicit instruction1(NOP1 _v) : v_(_v) {}

    static instruction1 jcn1(uint64_t a0, uint64_t a1) {
      return instruction1(JCN1{a0, a1});
    }

    static instruction1 nop1() { return instruction1(NOP1{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t cycles_jcn(const state1 &s) const {
      if (std::holds_alternative<NOP1>(this->v())) {
        return 8;
      }
      const auto &[cond, _] = std::get<JCN1>(this->v());
      uint64_t c1 = cond / 8;
      auto div1 = cond / 4;
      uint64_t c2 = div1 % UINT64_C(2);
      auto div2 = cond / 2;
      uint64_t c3 = div2 % UINT64_C(2);
      uint64_t c4 = cond % 2;
      bool base_cond = (s.acc1 == 0 && c2 == 1) || (s.carry1 && c3 == 1) ||
                       (!s.test_pin1 && c4 == 1);
      bool jump;
      if (c1 == 1) {
        jump = !base_cond;
      } else {
        jump = base_cond;
      }
      if (jump) {
        return 16;
      }
      return 8;
    }

    template <typename P, typename F>
    P instruction1_rec(F &&jCN1, P nOP1) const {
      return this->template instruction1_rect<P>(jCN1, std::move(nOP1));
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &, const uint64_t &>
    P instruction1_rect(F &&jCN1, P nOP1) const {
      if (std::holds_alternative<NOP1>(this->v())) {
        return nOP1;
      }
      const auto &[n, n0] = std::get<JCN1>(this->v());
      return jCN1(n, n0);
    }
  };

  static inline const uint64_t test_cycles_jcn_not_taken =
      instruction1::jcn1(4, 7).cycles_jcn(state1{1, false, true});

  struct instruction2 {
    // TYPES
    struct JMS2 {
      uint64_t a0;
    };

    struct NOP2 {};

    using variant_t = std::variant<JMS2, NOP2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instruction2() {}

    explicit instruction2(JMS2 _v) : v_(std::move(_v)) {}

    explicit instruction2(NOP2 _v) : v_(_v) {}

    static instruction2 jms2(uint64_t a0) { return instruction2(JMS2{a0}); }

    static instruction2 nop2() { return instruction2(NOP2{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F>
    P instruction2_rec(F &&jMS2, P nOP2) const {
      return this->template instruction2_rect<P>(jMS2, std::move(nOP2));
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P instruction2_rect(F &&jMS2, P nOP2) const {
      if (std::holds_alternative<NOP2>(this->v())) {
        return nOP2;
      }
      const auto &[n] = std::get<JMS2>(this->v());
      return jMS2(n);
    }
  };

  struct state2 {
    uint64_t acc2;
  };

  static uint64_t cycles_jms(const state2 &_x, const instruction2 &i);
  static inline const uint64_t test_cycles_jms_constant =
      cycles_jms(state2{0}, instruction2::jms2(77));
  enum class Instr3 {
    NOP3,
    ADD3,
    WRM3,
    FIM3,
    JMS3,
    JCNTAKEN3,
    JCNNOTTAKEN3,
    ISZTAKEN3,
    ISZZERO3
  };

  template <typename P>
  static P instr3_rect(P nOP3, P aDD3, P wRM3, P fIM3, P jMS3, P jCNTaken3,
                       P jCNNotTaken3, P iSZTaken3, P iSZZero3, Instr3 i) {
    switch (i) {
    case Instr3::NOP3: {
      return nOP3;
    }
    case Instr3::ADD3: {
      return aDD3;
    }
    case Instr3::WRM3: {
      return wRM3;
    }
    case Instr3::FIM3: {
      return fIM3;
    }
    case Instr3::JMS3: {
      return jMS3;
    }
    case Instr3::JCNTAKEN3: {
      return jCNTaken3;
    }
    case Instr3::JCNNOTTAKEN3: {
      return jCNNotTaken3;
    }
    case Instr3::ISZTAKEN3: {
      return iSZTaken3;
    }
    case Instr3::ISZZERO3: {
      return iSZZero3;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P instr3_rec(P nOP3, P aDD3, P wRM3, P fIM3, P jMS3, P jCNTaken3,
                      P jCNNotTaken3, P iSZTaken3, P iSZZero3, Instr3 i) {
    return instr3_rect<P>(std::move(nOP3), std::move(aDD3), std::move(wRM3),
                          std::move(fIM3), std::move(jMS3),
                          std::move(jCNTaken3), std::move(jCNNotTaken3),
                          std::move(iSZTaken3), std::move(iSZZero3), i);
  }

  static uint64_t cycles_min(Instr3 i);
  static inline const List<Instr3> all_instrs3 =
      List<Instr3>::of({Instr3::NOP3, Instr3::ADD3, Instr3::WRM3, Instr3::FIM3,
                        Instr3::JMS3, Instr3::JCNTAKEN3, Instr3::JCNNOTTAKEN3,
                        Instr3::ISZTAKEN3, Instr3::ISZZERO3});
  static inline const bool test_min_cycles_per_instruction =
      all_instrs3.forallb([](Instr3 i) { return 8 <= cycles_min(i); });
  enum class Instr4 {
    NOP4,
    ADD4,
    WRM4,
    FIM4,
    JMS4,
    JCNTAKEN4,
    JCNNOTTAKEN4,
    ISZTAKEN4,
    ISZZERO4
  };

  template <typename P>
  static P instr4_rect(P nOP4, P aDD4, P wRM4, P fIM4, P jMS4, P jCNTaken4,
                       P jCNNotTaken4, P iSZTaken4, P iSZZero4, Instr4 i) {
    switch (i) {
    case Instr4::NOP4: {
      return nOP4;
    }
    case Instr4::ADD4: {
      return aDD4;
    }
    case Instr4::WRM4: {
      return wRM4;
    }
    case Instr4::FIM4: {
      return fIM4;
    }
    case Instr4::JMS4: {
      return jMS4;
    }
    case Instr4::JCNTAKEN4: {
      return jCNTaken4;
    }
    case Instr4::JCNNOTTAKEN4: {
      return jCNNotTaken4;
    }
    case Instr4::ISZTAKEN4: {
      return iSZTaken4;
    }
    case Instr4::ISZZERO4: {
      return iSZZero4;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P instr4_rec(P nOP4, P aDD4, P wRM4, P fIM4, P jMS4, P jCNTaken4,
                      P jCNNotTaken4, P iSZTaken4, P iSZZero4, Instr4 i) {
    return instr4_rect<P>(std::move(nOP4), std::move(aDD4), std::move(wRM4),
                          std::move(fIM4), std::move(jMS4),
                          std::move(jCNTaken4), std::move(jCNNotTaken4),
                          std::move(iSZTaken4), std::move(iSZZero4), i);
  }

  static uint64_t cycles_max(Instr4 i);
  static inline const List<Instr4> all_instrs4 =
      List<Instr4>::of({Instr4::NOP4, Instr4::ADD4, Instr4::WRM4, Instr4::FIM4,
                        Instr4::JMS4, Instr4::JCNTAKEN4, Instr4::JCNNOTTAKEN4,
                        Instr4::ISZTAKEN4, Instr4::ISZZERO4});
  static inline const bool test_max_cycles_per_instruction =
      all_instrs4.forallb([](Instr4 i) { return cycles_max(i) <= 24; });

  struct state5 {
    uint64_t acc5;
    bool carry5;
    bool test5;
  };

  struct instruction5 {
    // TYPES
    struct NOP5 {};

    struct JCN5 {
      uint64_t a0;
    };

    struct INC5 {
      uint64_t a0;
    };

    using variant_t = std::variant<NOP5, JCN5, INC5>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instruction5() {}

    explicit instruction5(NOP5 _v) : v_(_v) {}

    explicit instruction5(JCN5 _v) : v_(std::move(_v)) {}

    explicit instruction5(INC5 _v) : v_(std::move(_v)) {}

    static instruction5 nop5() { return instruction5(NOP5{}); }

    static instruction5 jcn5(uint64_t a0) { return instruction5(JCN5{a0}); }

    static instruction5 inc5(uint64_t a0) { return instruction5(INC5{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    state5 execute5(state5 s) const {
      if (std::holds_alternative<INC5>(this->v())) {
        auto add1 = s.acc5 + 1;
        return state5{add1 % UINT64_C(16), s.carry5, s.test5};
      } else {
        return s;
      }
    }

    uint64_t cycles_sum(const state5 &s) const {
      if (std::holds_alternative<JCN5>(this->v())) {
        const auto &[n] = std::get<JCN5>(this->v());
        if (n / 8 == 1) {
          return 16;
        }
        if (s.acc5 == 0 && n / 4 % 2 == 1) {
          return 16;
        }
        return 8;
      } else {
        return 8;
      }
    }

    template <typename P, typename F, typename G>
    P instruction5_rec(P nOP5, F &&jCN5, G &&iNC5) const {
      return this->template instruction5_rect<P>(std::move(nOP5), jCN5, iNC5);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &>
    P instruction5_rect(P nOP5, F &&jCN5, G &&iNC5) const {
      if (std::holds_alternative<NOP5>(this->v())) {
        return nOP5;
      } else if (std::holds_alternative<JCN5>(this->v())) {
        const auto &[n] = std::get<JCN5>(this->v());
        return jCN5(n);
      } else {
        const auto &[n] = std::get<INC5>(this->v());
        return iNC5(n);
      }
    }
  };

  static uint64_t program_cycles5(state5 s, const List<instruction5> &prog);
  static inline const uint64_t test_instruction_cycle_sum =
      program_cycles5(
          state5{0, false, true},
          List<instruction5>::of({instruction5::jcn5(8), instruction5::inc5(0),
                                  instruction5::nop5()}));
  enum class Instruction6 { NOP6 };

  template <typename P> static P instruction6_rect(P nOP6) { return nOP6; }

  template <typename P> static P instruction6_rec(P nOP6) {
    return instruction6_rect<P>(std::move(nOP6));
  }

  struct state6 {
    uint64_t acc6;
  };

  static uint64_t cycles6(const state6 &_x);
  static uint64_t program_cycles6(const state6 &s,
                                  const List<Instruction6> &prog);
  static inline const uint64_t singleton_cycles6 = program_cycles6(
      state6{0},
      List<Instruction6>::cons(Instruction6::NOP6, List<Instruction6>::nil()));
  static inline const uint64_t three_nop_cycles6 = program_cycles6(
      state6{0}, List<Instruction6>::of({Instruction6::NOP6, Instruction6::NOP6,
                                         Instruction6::NOP6}));
  static inline const std::pair<uint64_t, uint64_t> test_program_cycles =
      std::make_pair(singleton_cycles6, three_nop_cycles6);
  enum class Instruction7 { NOP7 };

  template <typename P> static P instruction7_rect(P nOP7) { return nOP7; }

  template <typename P> static P instruction7_rec(P nOP7) {
    return instruction7_rect<P>(std::move(nOP7));
  }

  struct state7 {
    uint64_t acc7;
  };

  static uint64_t cycles7(const state7 &_x);
  static uint64_t program_cycles7(const state7 &s,
                                  const List<Instruction7> &prog);
  static inline const uint64_t test_program_cycles_single = program_cycles7(
      state7{16},
      List<Instruction7>::cons(Instruction7::NOP7, List<Instruction7>::nil()));
  static inline const std::pair<
      std::pair<
          std::pair<
              std::pair<std::pair<std::pair<uint64_t, uint64_t>, bool>, bool>,
              uint64_t>,
          std::pair<uint64_t, uint64_t>>,
      uint64_t> t = std::make_pair(
      std::make_pair(
          std::make_pair(
              std::make_pair(
                  std::make_pair(std::make_pair(test_cycles_jcn_not_taken,
                                                test_cycles_jms_constant),
                                 test_min_cycles_per_instruction),
                  test_max_cycles_per_instruction),
              test_instruction_cycle_sum),
          test_program_cycles),
      test_program_cycles_single);
};
