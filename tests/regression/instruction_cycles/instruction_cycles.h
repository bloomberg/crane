#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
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

  /// find whether a boolean function is satisfied by all the elements of a
  /// list.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename F0>
    requires std::is_invocable_r_v<bool, F0 &, A &>
  bool forallb(F0 &&f) const {
    const List<A> *_self = this;

    // Explicit stack for the non-tail recursion of forallb.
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
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = true;
        } else {
          const auto &[a, l0] = std::get<typename List<A>::Cons>(_sv.v());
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
      if (std::holds_alternative<instruction1::JCN1>(this->v())) {
        const auto &[cond, _] = std::get<instruction1::JCN1>(this->v());
        uint64_t c1 = cond / 8;
        auto _once1 = cond / 4;
        uint64_t c2 = _once1 % UINT64_C(2);
        auto _once2 = cond / 2;
        uint64_t c3 = _once2 % UINT64_C(2);
        uint64_t c4 = cond % 2;
        bool base_cond = (s.acc1 == UINT64_C(0) && c2 == 1) ||
                         (s.carry1 && c3 == 1) || (!s.test_pin1 && c4 == 1);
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
      } else {
        return 8;
      }
    }

    template <typename P, typename F0> P instruction1_rec(F0 &&f, P f0) const {
      return this->template instruction1_rect<P>(f, std::move(f0));
    }

    template <typename P, typename F0>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &,
                                     const uint64_t &>
    P instruction1_rect(F0 &&f, P f0) const {
      if (std::holds_alternative<instruction1::JCN1>(this->v())) {
        const auto &[n, n0] = std::get<instruction1::JCN1>(this->v());
        return f(n, n0);
      } else {
        return f0;
      }
    }
  };

  static inline const uint64_t test_cycles_jcn_not_taken =
      instruction1::jcn1(UINT64_C(4), UINT64_C(7)).cycles_jcn(
          state1{UINT64_C(1), false, true});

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

    template <typename P, typename F0> P instruction2_rec(F0 &&f, P f0) const {
      return this->template instruction2_rect<P>(f, std::move(f0));
    }

    template <typename P, typename F0>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P instruction2_rect(F0 &&f, P f0) const {
      if (std::holds_alternative<instruction2::JMS2>(this->v())) {
        const auto &[n] = std::get<instruction2::JMS2>(this->v());
        return f(n);
      } else {
        return f0;
      }
    }
  };

  struct state2 {
    uint64_t acc2;
  };

  static uint64_t cycles_jms(const state2 &_x, const instruction2 &i);
  static inline const uint64_t test_cycles_jms_constant =
      cycles_jms(state2{UINT64_C(0)}, instruction2::jms2(UINT64_C(77)));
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
  static P instr3_rect(P f, P f0, P f1, P f2, P f3, P f4, P f5, P f6, P f7,
                       Instr3 i) {
    switch (i) {
    case Instr3::NOP3: {
      return f;
    }
    case Instr3::ADD3: {
      return f0;
    }
    case Instr3::WRM3: {
      return f1;
    }
    case Instr3::FIM3: {
      return f2;
    }
    case Instr3::JMS3: {
      return f3;
    }
    case Instr3::JCNTAKEN3: {
      return f4;
    }
    case Instr3::JCNNOTTAKEN3: {
      return f5;
    }
    case Instr3::ISZTAKEN3: {
      return f6;
    }
    case Instr3::ISZZERO3: {
      return f7;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P instr3_rec(P f, P f0, P f1, P f2, P f3, P f4, P f5, P f6, P f7,
                      Instr3 i) {
    return instr3_rect<P>(std::move(f), std::move(f0), std::move(f1),
                          std::move(f2), std::move(f3), std::move(f4),
                          std::move(f5), std::move(f6), std::move(f7), i);
  }

  static uint64_t cycles_min(Instr3 i);
  static inline const List<Instr3> all_instrs3 =
      List<Instr3>::cons(
          Instr3::NOP3,
          List<Instr3>::cons(
              Instr3::ADD3,
              List<Instr3>::cons(
                  Instr3::WRM3,
                  List<Instr3>::cons(
                      Instr3::FIM3, List<Instr3>::cons(
                                        Instr3::JMS3, List<Instr3>::cons(
                                                          Instr3::JCNTAKEN3,
                                                          List<Instr3>::cons(
                                                              Instr3::JCNNOTTAKEN3,
                                                              List<Instr3>::cons(
                                                                  Instr3::ISZTAKEN3,
                                                                  List<Instr3>::cons(
                                                                      Instr3::ISZZERO3,
                                                                      List<
                                                                          Instr3>::nil())))))))));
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
  static P instr4_rect(P f, P f0, P f1, P f2, P f3, P f4, P f5, P f6, P f7,
                       Instr4 i) {
    switch (i) {
    case Instr4::NOP4: {
      return f;
    }
    case Instr4::ADD4: {
      return f0;
    }
    case Instr4::WRM4: {
      return f1;
    }
    case Instr4::FIM4: {
      return f2;
    }
    case Instr4::JMS4: {
      return f3;
    }
    case Instr4::JCNTAKEN4: {
      return f4;
    }
    case Instr4::JCNNOTTAKEN4: {
      return f5;
    }
    case Instr4::ISZTAKEN4: {
      return f6;
    }
    case Instr4::ISZZERO4: {
      return f7;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P instr4_rec(P f, P f0, P f1, P f2, P f3, P f4, P f5, P f6, P f7,
                      Instr4 i) {
    return instr4_rect<P>(std::move(f), std::move(f0), std::move(f1),
                          std::move(f2), std::move(f3), std::move(f4),
                          std::move(f5), std::move(f6), std::move(f7), i);
  }

  static uint64_t cycles_max(Instr4 i);
  static inline const List<Instr4> all_instrs4 =
      List<Instr4>::cons(
          Instr4::NOP4,
          List<Instr4>::cons(
              Instr4::ADD4,
              List<Instr4>::cons(
                  Instr4::WRM4,
                  List<Instr4>::cons(
                      Instr4::FIM4, List<Instr4>::cons(
                                        Instr4::JMS4, List<Instr4>::cons(
                                                          Instr4::JCNTAKEN4,
                                                          List<Instr4>::cons(
                                                              Instr4::JCNNOTTAKEN4,
                                                              List<Instr4>::cons(
                                                                  Instr4::ISZTAKEN4,
                                                                  List<Instr4>::cons(
                                                                      Instr4::ISZZERO4,
                                                                      List<
                                                                          Instr4>::nil())))))))));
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
      if (std::holds_alternative<instruction5::INC5>(this->v())) {
        auto _once1 = s.acc5 + UINT64_C(1);
        return state5{_once1 % UINT64_C(16), s.carry5, s.test5};
      } else {
        return s;
      }
    }

    uint64_t cycles_sum(const state5 &s) const {
      if (std::holds_alternative<instruction5::JCN5>(this->v())) {
        const auto &[n] = std::get<instruction5::JCN5>(this->v());
        if (n / 8 == 1) {
          return 16;
        }
        if (s.acc5 == UINT64_C(0) && n / 4 % 2 == 1) {
          return 16;
        }
        return 8;
      } else {
        return 8;
      }
    }

    template <typename P, typename F1, typename F2>
    P instruction5_rec(P f, F1 &&f0, F2 &&f1) const {
      return this->template instruction5_rect<P>(std::move(f), f0, f1);
    }

    template <typename P, typename F1, typename F2>
      requires std::is_invocable_r_v<P, F1 &, const uint64_t &> &&
               std::is_invocable_r_v<P, F2 &, const uint64_t &>
    P instruction5_rect(P f, F1 &&f0, F2 &&f1) const {
      if (std::holds_alternative<instruction5::NOP5>(this->v())) {
        return f;
      } else if (std::holds_alternative<instruction5::JCN5>(this->v())) {
        const auto &[n] = std::get<instruction5::JCN5>(this->v());
        return f0(n);
      } else {
        const auto &[n] = std::get<instruction5::INC5>(this->v());
        return f1(n);
      }
    }
  };

  static uint64_t program_cycles5(state5 s, const List<instruction5> &prog);
  static inline const uint64_t test_instruction_cycle_sum = program_cycles5(
      state5{UINT64_C(0), false, true},
      List<instruction5>::cons(
          instruction5::jcn5(UINT64_C(8)),
          List<instruction5>::cons(
              instruction5::inc5(UINT64_C(0)),
              List<instruction5>::cons(instruction5::nop5(),
                                       List<instruction5>::nil()))));
  enum class Instruction6 { NOP6 };

  template <typename P> static P instruction6_rect(P f) { return f; }

  template <typename P> static P instruction6_rec(P f) {
    return instruction6_rect<P>(std::move(f));
  }

  struct state6 {
    uint64_t acc6;
  };

  static uint64_t cycles6(const state6 &_x);
  static uint64_t program_cycles6(const state6 &s,
                                  const List<Instruction6> &prog);
  static inline const uint64_t singleton_cycles6 = program_cycles6(
      state6{UINT64_C(0)},
      List<Instruction6>::cons(Instruction6::NOP6, List<Instruction6>::nil()));
  static inline const uint64_t three_nop_cycles6 = program_cycles6(
      state6{UINT64_C(0)},
      List<Instruction6>::cons(
          Instruction6::NOP6,
          List<Instruction6>::cons(
              Instruction6::NOP6,
              List<Instruction6>::cons(Instruction6::NOP6,
                                       List<Instruction6>::nil()))));
  static inline const std::pair<uint64_t, uint64_t> test_program_cycles =
      std::make_pair(singleton_cycles6, three_nop_cycles6);
  enum class Instruction7 { NOP7 };

  template <typename P> static P instruction7_rect(P f) { return f; }

  template <typename P> static P instruction7_rec(P f) {
    return instruction7_rect<P>(std::move(f));
  }

  struct state7 {
    uint64_t acc7;
  };

  static uint64_t cycles7(const state7 &_x);
  static uint64_t program_cycles7(const state7 &s,
                                  const List<Instruction7> &prog);
  static inline const uint64_t test_program_cycles_single = program_cycles7(
      state7{UINT64_C(16)},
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
