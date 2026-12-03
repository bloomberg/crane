#pragma once
/// @file

#include "crane_fn.h"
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
};

struct InstructionClassifiers {
  struct instr_acc {
    // TYPES
    struct LDM {
      uint64_t a0;
    };

    struct LD {
      uint64_t a0;
    };

    struct ADD {
      uint64_t a0;
    };

    struct SUB {
      uint64_t a0;
    };

    struct INC {
      uint64_t a0;
    };

    struct XCH {
      uint64_t a0;
    };

    struct BBL {
      uint64_t a0;
    };

    struct SBM {};

    struct RDM {};

    struct RDR {};

    struct ADM {};

    struct RD0 {};

    struct RD1 {};

    struct RD2 {};

    struct RD3 {};

    struct CLB {};

    struct CMA {};

    struct IAC {};

    struct DAC {};

    struct RAL {};

    struct RAR {};

    struct TCC {};

    struct TCS {};

    struct DAA {};

    struct KBP {};

    struct NOP_acc {};

    using variant_t = std::variant<LDM, LD, ADD, SUB, INC, XCH, BBL, SBM, RDM,
                                   RDR, ADM, RD0, RD1, RD2, RD3, CLB, CMA, IAC,
                                   DAC, RAL, RAR, TCC, TCS, DAA, KBP, NOP_acc>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instr_acc() {}

    explicit instr_acc(LDM _v) : v_(std::move(_v)) {}

    explicit instr_acc(LD _v) : v_(std::move(_v)) {}

    explicit instr_acc(ADD _v) : v_(std::move(_v)) {}

    explicit instr_acc(SUB _v) : v_(std::move(_v)) {}

    explicit instr_acc(INC _v) : v_(std::move(_v)) {}

    explicit instr_acc(XCH _v) : v_(std::move(_v)) {}

    explicit instr_acc(BBL _v) : v_(std::move(_v)) {}

    explicit instr_acc(SBM _v) : v_(_v) {}

    explicit instr_acc(RDM _v) : v_(_v) {}

    explicit instr_acc(RDR _v) : v_(_v) {}

    explicit instr_acc(ADM _v) : v_(_v) {}

    explicit instr_acc(RD0 _v) : v_(_v) {}

    explicit instr_acc(RD1 _v) : v_(_v) {}

    explicit instr_acc(RD2 _v) : v_(_v) {}

    explicit instr_acc(RD3 _v) : v_(_v) {}

    explicit instr_acc(CLB _v) : v_(_v) {}

    explicit instr_acc(CMA _v) : v_(_v) {}

    explicit instr_acc(IAC _v) : v_(_v) {}

    explicit instr_acc(DAC _v) : v_(_v) {}

    explicit instr_acc(RAL _v) : v_(_v) {}

    explicit instr_acc(RAR _v) : v_(_v) {}

    explicit instr_acc(TCC _v) : v_(_v) {}

    explicit instr_acc(TCS _v) : v_(_v) {}

    explicit instr_acc(DAA _v) : v_(_v) {}

    explicit instr_acc(KBP _v) : v_(_v) {}

    explicit instr_acc(NOP_acc _v) : v_(_v) {}

    static instr_acc ldm(uint64_t a0) { return instr_acc(LDM{a0}); }

    static instr_acc ld(uint64_t a0) { return instr_acc(LD{a0}); }

    static instr_acc add(uint64_t a0) { return instr_acc(ADD{a0}); }

    static instr_acc sub(uint64_t a0) { return instr_acc(SUB{a0}); }

    static instr_acc inc(uint64_t a0) { return instr_acc(INC{a0}); }

    static instr_acc xch(uint64_t a0) { return instr_acc(XCH{a0}); }

    static instr_acc bbl(uint64_t a0) { return instr_acc(BBL{a0}); }

    static instr_acc sbm() { return instr_acc(SBM{}); }

    static instr_acc rdm() { return instr_acc(RDM{}); }

    static instr_acc rdr() { return instr_acc(RDR{}); }

    static instr_acc adm() { return instr_acc(ADM{}); }

    static instr_acc rd0() { return instr_acc(RD0{}); }

    static instr_acc rd1() { return instr_acc(RD1{}); }

    static instr_acc rd2() { return instr_acc(RD2{}); }

    static instr_acc rd3() { return instr_acc(RD3{}); }

    static instr_acc clb() { return instr_acc(CLB{}); }

    static instr_acc cma() { return instr_acc(CMA{}); }

    static instr_acc iac() { return instr_acc(IAC{}); }

    static instr_acc dac() { return instr_acc(DAC{}); }

    static instr_acc ral() { return instr_acc(RAL{}); }

    static instr_acc rar() { return instr_acc(RAR{}); }

    static instr_acc tcc() { return instr_acc(TCC{}); }

    static instr_acc tcs() { return instr_acc(TCS{}); }

    static instr_acc daa() { return instr_acc(DAA{}); }

    static instr_acc kbp() { return instr_acc(KBP{}); }

    static instr_acc nop_acc() { return instr_acc(NOP_acc{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    bool writes_acc() const {
      if (std::holds_alternative<NOP_acc>(this->v())) {
        return false;
      } else {
        return true;
      }
    }

    template <typename P, typename F, typename G, typename H, typename I,
              typename J, typename K, typename L>
    P instr_acc_rec(F &&lDM, G &&lD, H &&aDD, I &&sUB, J &&iNC, K &&xCH,
                    L &&bBL, P sBM, P rDM, P rDR, P aDM, P rD0, P rD1, P rD2,
                    P rD3, P cLB, P cMA, P iAC, P dAC, P rAL, P rAR, P tCC,
                    P tCS, P dAA, P kBP, P nOP_acc) const {
      return this->template instr_acc_rect<P>(
          lDM, lD, aDD, sUB, iNC, xCH, bBL, std::move(sBM), std::move(rDM),
          std::move(rDR), std::move(aDM), std::move(rD0), std::move(rD1),
          std::move(rD2), std::move(rD3), std::move(cLB), std::move(cMA),
          std::move(iAC), std::move(dAC), std::move(rAL), std::move(rAR),
          std::move(tCC), std::move(tCS), std::move(dAA), std::move(kBP),
          std::move(nOP_acc));
    }

    template <typename P, typename F, typename G, typename H, typename I,
              typename J, typename K, typename L>
      requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &> &&
               std::is_invocable_r_v<P, H &, const uint64_t &> &&
               std::is_invocable_r_v<P, I &, const uint64_t &> &&
               std::is_invocable_r_v<P, J &, const uint64_t &> &&
               std::is_invocable_r_v<P, K &, const uint64_t &> &&
               std::is_invocable_r_v<P, L &, const uint64_t &>
    P instr_acc_rect(F &&lDM, G &&lD, H &&aDD, I &&sUB, J &&iNC, K &&xCH,
                     L &&bBL, P sBM, P rDM, P rDR, P aDM, P rD0, P rD1, P rD2,
                     P rD3, P cLB, P cMA, P iAC, P dAC, P rAL, P rAR, P tCC,
                     P tCS, P dAA, P kBP, P nOP_acc) const {
      if (std::holds_alternative<LDM>(this->v())) {
        const auto &[n] = std::get<LDM>(this->v());
        return lDM(n);
      } else if (std::holds_alternative<LD>(this->v())) {
        const auto &[n] = std::get<LD>(this->v());
        return lD(n);
      } else if (std::holds_alternative<ADD>(this->v())) {
        const auto &[n] = std::get<ADD>(this->v());
        return aDD(n);
      } else if (std::holds_alternative<SUB>(this->v())) {
        const auto &[n] = std::get<SUB>(this->v());
        return sUB(n);
      } else if (std::holds_alternative<INC>(this->v())) {
        const auto &[n] = std::get<INC>(this->v());
        return iNC(n);
      } else if (std::holds_alternative<XCH>(this->v())) {
        const auto &[n] = std::get<XCH>(this->v());
        return xCH(n);
      } else if (std::holds_alternative<BBL>(this->v())) {
        const auto &[n] = std::get<BBL>(this->v());
        return bBL(n);
      } else if (std::holds_alternative<SBM>(this->v())) {
        return sBM;
      } else if (std::holds_alternative<RDM>(this->v())) {
        return rDM;
      } else if (std::holds_alternative<RDR>(this->v())) {
        return rDR;
      } else if (std::holds_alternative<ADM>(this->v())) {
        return aDM;
      } else if (std::holds_alternative<RD0>(this->v())) {
        return rD0;
      } else if (std::holds_alternative<RD1>(this->v())) {
        return rD1;
      } else if (std::holds_alternative<RD2>(this->v())) {
        return rD2;
      } else if (std::holds_alternative<RD3>(this->v())) {
        return rD3;
      } else if (std::holds_alternative<CLB>(this->v())) {
        return cLB;
      } else if (std::holds_alternative<CMA>(this->v())) {
        return cMA;
      } else if (std::holds_alternative<IAC>(this->v())) {
        return iAC;
      } else if (std::holds_alternative<DAC>(this->v())) {
        return dAC;
      } else if (std::holds_alternative<RAL>(this->v())) {
        return rAL;
      } else if (std::holds_alternative<RAR>(this->v())) {
        return rAR;
      } else if (std::holds_alternative<TCC>(this->v())) {
        return tCC;
      } else if (std::holds_alternative<TCS>(this->v())) {
        return tCS;
      } else if (std::holds_alternative<DAA>(this->v())) {
        return dAA;
      } else if (std::holds_alternative<KBP>(this->v())) {
        return kBP;
      } else {
        return nOP_acc;
      }
    }
  };

  static uint64_t count_writes_acc(const List<instr_acc> &prog);
  static inline const uint64_t test_writes_acc = count_writes_acc(
      List<instr_acc>::of(
          {instr_acc::nop_acc(), instr_acc::ldm(9), instr_acc::rar(),
           instr_acc::kbp(), instr_acc::nop_acc(), instr_acc::add(1)}));

  struct instr_ram {
    // TYPES
    struct WRM {};

    struct WMP {};

    struct WR0 {};

    struct WR1 {};

    struct WR2 {};

    struct WR3 {};

    struct NOP_ram {};

    struct ADD_ram {
      uint64_t a0;
    };

    using variant_t =
        std::variant<WRM, WMP, WR0, WR1, WR2, WR3, NOP_ram, ADD_ram>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instr_ram() {}

    explicit instr_ram(WRM _v) : v_(_v) {}

    explicit instr_ram(WMP _v) : v_(_v) {}

    explicit instr_ram(WR0 _v) : v_(_v) {}

    explicit instr_ram(WR1 _v) : v_(_v) {}

    explicit instr_ram(WR2 _v) : v_(_v) {}

    explicit instr_ram(WR3 _v) : v_(_v) {}

    explicit instr_ram(NOP_ram _v) : v_(_v) {}

    explicit instr_ram(ADD_ram _v) : v_(std::move(_v)) {}

    static instr_ram wrm() { return instr_ram(WRM{}); }

    static instr_ram wmp() { return instr_ram(WMP{}); }

    static instr_ram wr0() { return instr_ram(WR0{}); }

    static instr_ram wr1() { return instr_ram(WR1{}); }

    static instr_ram wr2() { return instr_ram(WR2{}); }

    static instr_ram wr3() { return instr_ram(WR3{}); }

    static instr_ram nop_ram() { return instr_ram(NOP_ram{}); }

    static instr_ram add_ram(uint64_t a0) { return instr_ram(ADD_ram{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    bool writes_ram() const {
      if (std::holds_alternative<NOP_ram>(this->v())) {
        return false;
      } else if (std::holds_alternative<ADD_ram>(this->v())) {
        return false;
      } else {
        return true;
      }
    }

    template <typename P, typename F>
    P instr_ram_rec(P wRM, P wMP, P wR0, P wR1, P wR2, P wR3, P nOP_ram,
                    F &&aDD_ram) const {
      return this->template instr_ram_rect<P>(
          std::move(wRM), std::move(wMP), std::move(wR0), std::move(wR1),
          std::move(wR2), std::move(wR3), std::move(nOP_ram), aDD_ram);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P instr_ram_rect(P wRM, P wMP, P wR0, P wR1, P wR2, P wR3, P nOP_ram,
                     F &&aDD_ram) const {
      if (std::holds_alternative<WRM>(this->v())) {
        return wRM;
      } else if (std::holds_alternative<WMP>(this->v())) {
        return wMP;
      } else if (std::holds_alternative<WR0>(this->v())) {
        return wR0;
      } else if (std::holds_alternative<WR1>(this->v())) {
        return wR1;
      } else if (std::holds_alternative<WR2>(this->v())) {
        return wR2;
      } else if (std::holds_alternative<WR3>(this->v())) {
        return wR3;
      } else if (std::holds_alternative<NOP_ram>(this->v())) {
        return nOP_ram;
      } else {
        const auto &[n] = std::get<ADD_ram>(this->v());
        return aDD_ram(n);
      }
    }
  };

  static uint64_t count_writes_ram(const List<instr_ram> &prog);
  static inline const uint64_t test_writes_ram = count_writes_ram(
      List<instr_ram>::of(
          {instr_ram::nop_ram(), instr_ram::wrm(), instr_ram::add_ram(3),
           instr_ram::wr3(), instr_ram::wmp(), instr_ram::nop_ram()}));

  struct instr_regs {
    // TYPES
    struct XCH_regs {
      uint64_t a0;
    };

    struct INC_regs {
      uint64_t a0;
    };

    struct FIM {
      uint64_t a0;
      uint64_t a1;
    };

    struct FIN {
      uint64_t a0;
    };

    struct ISZ {
      uint64_t a0;
      uint64_t a1;
    };

    struct NOP_regs {};

    struct ADD_regs {
      uint64_t a0;
    };

    using variant_t =
        std::variant<XCH_regs, INC_regs, FIM, FIN, ISZ, NOP_regs, ADD_regs>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instr_regs() {}

    explicit instr_regs(XCH_regs _v) : v_(std::move(_v)) {}

    explicit instr_regs(INC_regs _v) : v_(std::move(_v)) {}

    explicit instr_regs(FIM _v) : v_(std::move(_v)) {}

    explicit instr_regs(FIN _v) : v_(std::move(_v)) {}

    explicit instr_regs(ISZ _v) : v_(std::move(_v)) {}

    explicit instr_regs(NOP_regs _v) : v_(_v) {}

    explicit instr_regs(ADD_regs _v) : v_(std::move(_v)) {}

    static instr_regs xch_regs(uint64_t a0) { return instr_regs(XCH_regs{a0}); }

    static instr_regs inc_regs(uint64_t a0) { return instr_regs(INC_regs{a0}); }

    static instr_regs fim(uint64_t a0, uint64_t a1) {
      return instr_regs(FIM{a0, a1});
    }

    static instr_regs fin(uint64_t a0) { return instr_regs(FIN{a0}); }

    static instr_regs isz(uint64_t a0, uint64_t a1) {
      return instr_regs(ISZ{a0, a1});
    }

    static instr_regs nop_regs() { return instr_regs(NOP_regs{}); }

    static instr_regs add_regs(uint64_t a0) { return instr_regs(ADD_regs{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    bool writes_regs() const {
      if (std::holds_alternative<NOP_regs>(this->v())) {
        return false;
      } else if (std::holds_alternative<ADD_regs>(this->v())) {
        return false;
      } else {
        return true;
      }
    }

    template <typename P, typename F, typename G, typename H, typename I,
              typename J, typename K>
    P instr_regs_rec(F &&xCH_regs, G &&iNC_regs, H &&fIM, I &&fIN, J &&iSZ,
                     P nOP_regs, K &&aDD_regs) const {
      return this->template instr_regs_rect<P>(
          xCH_regs, iNC_regs, fIM, fIN, iSZ, std::move(nOP_regs), aDD_regs);
    }

    template <typename P, typename F, typename G, typename H, typename I,
              typename J, typename K>
      requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &> &&
               std::is_invocable_r_v<P, H &, const uint64_t &,
                                     const uint64_t &> &&
               std::is_invocable_r_v<P, I &, const uint64_t &> &&
               std::is_invocable_r_v<P, J &, const uint64_t &,
                                     const uint64_t &> &&
               std::is_invocable_r_v<P, K &, const uint64_t &>
    P instr_regs_rect(F &&xCH_regs, G &&iNC_regs, H &&fIM, I &&fIN, J &&iSZ,
                      P nOP_regs, K &&aDD_regs) const {
      if (std::holds_alternative<XCH_regs>(this->v())) {
        const auto &[n] = std::get<XCH_regs>(this->v());
        return xCH_regs(n);
      } else if (std::holds_alternative<INC_regs>(this->v())) {
        const auto &[n] = std::get<INC_regs>(this->v());
        return iNC_regs(n);
      } else if (std::holds_alternative<FIM>(this->v())) {
        const auto &[n, n0] = std::get<FIM>(this->v());
        return fIM(n, n0);
      } else if (std::holds_alternative<FIN>(this->v())) {
        const auto &[n] = std::get<FIN>(this->v());
        return fIN(n);
      } else if (std::holds_alternative<ISZ>(this->v())) {
        const auto &[n, n0] = std::get<ISZ>(this->v());
        return iSZ(n, n0);
      } else if (std::holds_alternative<NOP_regs>(this->v())) {
        return nOP_regs;
      } else {
        const auto &[n] = std::get<ADD_regs>(this->v());
        return aDD_regs(n);
      }
    }
  };

  static uint64_t count_writes_regs(const List<instr_regs> &prog);
  static inline const uint64_t test_writes_regs = count_writes_regs(
      List<instr_regs>::of({instr_regs::nop_regs(), instr_regs::fim(0, 12),
                            instr_regs::add_regs(1), instr_regs::inc_regs(7),
                            instr_regs::isz(1, 2)}));

  struct instr_jump {
    // TYPES
    struct JCN {
      uint64_t a0;
      uint64_t a1;
    };

    struct JUN {
      uint64_t a0;
    };

    struct JMS {
      uint64_t a0;
    };

    struct JIN {
      uint64_t a0;
    };

    struct BBL_jump {
      uint64_t a0;
    };

    struct ISZ_jump {
      uint64_t a0;
      uint64_t a1;
    };

    struct ADD_jump {
      uint64_t a0;
    };

    struct NOP_jump {};

    using variant_t = std::variant<JCN, JUN, JMS, JIN, BBL_jump, ISZ_jump,
                                   ADD_jump, NOP_jump>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instr_jump() {}

    explicit instr_jump(JCN _v) : v_(std::move(_v)) {}

    explicit instr_jump(JUN _v) : v_(std::move(_v)) {}

    explicit instr_jump(JMS _v) : v_(std::move(_v)) {}

    explicit instr_jump(JIN _v) : v_(std::move(_v)) {}

    explicit instr_jump(BBL_jump _v) : v_(std::move(_v)) {}

    explicit instr_jump(ISZ_jump _v) : v_(std::move(_v)) {}

    explicit instr_jump(ADD_jump _v) : v_(std::move(_v)) {}

    explicit instr_jump(NOP_jump _v) : v_(_v) {}

    static instr_jump jcn(uint64_t a0, uint64_t a1) {
      return instr_jump(JCN{a0, a1});
    }

    static instr_jump jun(uint64_t a0) { return instr_jump(JUN{a0}); }

    static instr_jump jms(uint64_t a0) { return instr_jump(JMS{a0}); }

    static instr_jump jin(uint64_t a0) { return instr_jump(JIN{a0}); }

    static instr_jump bbl_jump(uint64_t a0) { return instr_jump(BBL_jump{a0}); }

    static instr_jump isz_jump(uint64_t a0, uint64_t a1) {
      return instr_jump(ISZ_jump{a0, a1});
    }

    static instr_jump add_jump(uint64_t a0) { return instr_jump(ADD_jump{a0}); }

    static instr_jump nop_jump() { return instr_jump(NOP_jump{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    bool is_jump() const {
      if (std::holds_alternative<ADD_jump>(this->v())) {
        return false;
      } else if (std::holds_alternative<NOP_jump>(this->v())) {
        return false;
      } else {
        return true;
      }
    }

    template <typename P, typename F, typename G, typename H, typename I,
              typename J, typename K, typename L>
    P instr_jump_rec(F &&jCN, G &&jUN, H &&jMS, I &&jIN, J &&bBL_jump,
                     K &&iSZ_jump, L &&aDD_jump, P nOP_jump) const {
      return this->template instr_jump_rect<P>(
          jCN, jUN, jMS, jIN, bBL_jump, iSZ_jump, aDD_jump,
          std::move(nOP_jump));
    }

    template <typename P, typename F, typename G, typename H, typename I,
              typename J, typename K, typename L>
      requires std::is_invocable_r_v<P, F &, const uint64_t &,
                                     const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &> &&
               std::is_invocable_r_v<P, H &, const uint64_t &> &&
               std::is_invocable_r_v<P, I &, const uint64_t &> &&
               std::is_invocable_r_v<P, J &, const uint64_t &> &&
               std::is_invocable_r_v<P, K &, const uint64_t &,
                                     const uint64_t &> &&
               std::is_invocable_r_v<P, L &, const uint64_t &>
    P instr_jump_rect(F &&jCN, G &&jUN, H &&jMS, I &&jIN, J &&bBL_jump,
                      K &&iSZ_jump, L &&aDD_jump, P nOP_jump) const {
      if (std::holds_alternative<JCN>(this->v())) {
        const auto &[n, n0] = std::get<JCN>(this->v());
        return jCN(n, n0);
      } else if (std::holds_alternative<JUN>(this->v())) {
        const auto &[n] = std::get<JUN>(this->v());
        return jUN(n);
      } else if (std::holds_alternative<JMS>(this->v())) {
        const auto &[n] = std::get<JMS>(this->v());
        return jMS(n);
      } else if (std::holds_alternative<JIN>(this->v())) {
        const auto &[n] = std::get<JIN>(this->v());
        return jIN(n);
      } else if (std::holds_alternative<BBL_jump>(this->v())) {
        const auto &[n] = std::get<BBL_jump>(this->v());
        return bBL_jump(n);
      } else if (std::holds_alternative<ISZ_jump>(this->v())) {
        const auto &[n, n0] = std::get<ISZ_jump>(this->v());
        return iSZ_jump(n, n0);
      } else if (std::holds_alternative<ADD_jump>(this->v())) {
        const auto &[n] = std::get<ADD_jump>(this->v());
        return aDD_jump(n);
      } else {
        return nOP_jump;
      }
    }
  };

  static uint64_t count_jumps(const List<instr_jump> &prog);
  static inline const uint64_t test_jump_classifier = count_jumps(
      List<instr_jump>::of({instr_jump::add_jump(0), instr_jump::jcn(4, 8),
                            instr_jump::nop_jump(), instr_jump::jms(33),
                            instr_jump::isz_jump(1, 2)}));
  static inline const std::pair<
      std::pair<std::pair<uint64_t, uint64_t>, uint64_t>, uint64_t> t =
      std::make_pair(
          std::make_pair(std::make_pair(test_writes_acc, test_writes_ram),
                         test_writes_regs),
          test_jump_classifier);
};
