#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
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

  List<A> skipn(uint64_t n) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    while (n != 0) {
      uint64_t n0 = n - 1;
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return List<A>::nil();
      } else {
        const auto &[_, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        n = n0;
      }
    }
    return *cur;
  }

  List<A> firstn(uint64_t n) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      if (n == 0) {
        auto _value = List<A>::nil();
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      uint64_t n0 = n - 1;
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<A>::nil();
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l0] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(a, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur = l0.get();
        n = n0;
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct ListDef {
  template <typename A> static A nth(uint64_t n, const List<A> &l, A default_);
};

struct CpuEmulator {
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

  struct state {
    uint64_t ex_acc;
    List<uint64_t> ex_regs;
    bool ex_carry;
    uint64_t ex_pc;
    List<uint64_t> ex_stack;
    uint64_t ex_pair_bus;
    List<uint64_t> ex_ports;
  };

  static uint64_t get_reg(const state &s, uint64_t r);
  static List<uint64_t> set_reg(const state &s, uint64_t r, uint64_t v);
  static uint64_t pair_base(uint64_t r);
  static uint64_t get_pair(const state &s, uint64_t r);
  static List<uint64_t> set_pair(const state &s, uint64_t r, uint64_t v);
  static List<uint64_t> push_return(const state &s, uint64_t ret);

  struct instr {
    // TYPES
    struct NOP {};

    struct LDM {
      uint64_t n;
    };

    struct LD {
      uint64_t r;
    };

    struct XCH {
      uint64_t r;
    };

    struct INC {
      uint64_t r;
    };

    struct ADD {
      uint64_t r;
    };

    struct SUB {
      uint64_t r;
    };

    struct IAC {};

    struct DAC {};

    struct CLC {};

    struct STC {};

    struct CMC {};

    struct CMA {};

    struct CLB {};

    struct RAL {};

    struct RAR {};

    struct TCC {};

    struct TCS {};

    struct DAA {};

    struct KBP {};

    struct JUN {
      uint64_t a;
    };

    struct JMS {
      uint64_t a;
    };

    struct JCN {
      uint64_t c;
      uint64_t a;
    };

    struct FIM {
      uint64_t r;
      uint64_t d;
    };

    struct SRC {
      uint64_t r;
    };

    struct FIN {
      uint64_t r;
    };

    struct JIN {
      uint64_t r;
    };

    struct ISZ {
      uint64_t r;
      uint64_t a;
    };

    struct BBL {
      uint64_t d;
    };

    using variant_t =
        std::variant<NOP, LDM, LD, XCH, INC, ADD, SUB, IAC, DAC, CLC, STC, CMC,
                     CMA, CLB, RAL, RAR, TCC, TCS, DAA, KBP, JUN, JMS, JCN, FIM,
                     SRC, FIN, JIN, ISZ, BBL>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instr() {}

    explicit instr(NOP _v) : v_(_v) {}

    explicit instr(LDM _v) : v_(std::move(_v)) {}

    explicit instr(LD _v) : v_(std::move(_v)) {}

    explicit instr(XCH _v) : v_(std::move(_v)) {}

    explicit instr(INC _v) : v_(std::move(_v)) {}

    explicit instr(ADD _v) : v_(std::move(_v)) {}

    explicit instr(SUB _v) : v_(std::move(_v)) {}

    explicit instr(IAC _v) : v_(_v) {}

    explicit instr(DAC _v) : v_(_v) {}

    explicit instr(CLC _v) : v_(_v) {}

    explicit instr(STC _v) : v_(_v) {}

    explicit instr(CMC _v) : v_(_v) {}

    explicit instr(CMA _v) : v_(_v) {}

    explicit instr(CLB _v) : v_(_v) {}

    explicit instr(RAL _v) : v_(_v) {}

    explicit instr(RAR _v) : v_(_v) {}

    explicit instr(TCC _v) : v_(_v) {}

    explicit instr(TCS _v) : v_(_v) {}

    explicit instr(DAA _v) : v_(_v) {}

    explicit instr(KBP _v) : v_(_v) {}

    explicit instr(JUN _v) : v_(std::move(_v)) {}

    explicit instr(JMS _v) : v_(std::move(_v)) {}

    explicit instr(JCN _v) : v_(std::move(_v)) {}

    explicit instr(FIM _v) : v_(std::move(_v)) {}

    explicit instr(SRC _v) : v_(std::move(_v)) {}

    explicit instr(FIN _v) : v_(std::move(_v)) {}

    explicit instr(JIN _v) : v_(std::move(_v)) {}

    explicit instr(ISZ _v) : v_(std::move(_v)) {}

    explicit instr(BBL _v) : v_(std::move(_v)) {}

    static instr nop() { return instr(NOP{}); }

    static instr ldm(uint64_t n) { return instr(LDM{n}); }

    static instr ld(uint64_t r) { return instr(LD{r}); }

    static instr xch(uint64_t r) { return instr(XCH{r}); }

    static instr inc(uint64_t r) { return instr(INC{r}); }

    static instr add(uint64_t r) { return instr(ADD{r}); }

    static instr sub(uint64_t r) { return instr(SUB{r}); }

    static instr iac() { return instr(IAC{}); }

    static instr dac() { return instr(DAC{}); }

    static instr clc() { return instr(CLC{}); }

    static instr stc() { return instr(STC{}); }

    static instr cmc() { return instr(CMC{}); }

    static instr cma() { return instr(CMA{}); }

    static instr clb() { return instr(CLB{}); }

    static instr ral() { return instr(RAL{}); }

    static instr rar() { return instr(RAR{}); }

    static instr tcc() { return instr(TCC{}); }

    static instr tcs() { return instr(TCS{}); }

    static instr daa() { return instr(DAA{}); }

    static instr kbp() { return instr(KBP{}); }

    static instr jun(uint64_t a) { return instr(JUN{a}); }

    static instr jms(uint64_t a) { return instr(JMS{a}); }

    static instr jcn(uint64_t c, uint64_t a) { return instr(JCN{c, a}); }

    static instr fim(uint64_t r, uint64_t d) { return instr(FIM{r, d}); }

    static instr src(uint64_t r) { return instr(SRC{r}); }

    static instr fin(uint64_t r) { return instr(FIN{r}); }

    static instr jin(uint64_t r) { return instr(JIN{r}); }

    static instr isz(uint64_t r, uint64_t a) { return instr(ISZ{r, a}); }

    static instr bbl(uint64_t d) { return instr(BBL{d}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F1, typename F2, typename F3, typename F4,
            typename F5, typename F6, typename F20, typename F21, typename F22,
            typename F23, typename F24, typename F25, typename F26,
            typename F27, typename F28>
    requires std::is_invocable_r_v<P, F1 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F2 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F3 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F4 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F5 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F6 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F20 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F21 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F22 &, const uint64_t &,
                                   const uint64_t &> &&
             std::is_invocable_r_v<P, F23 &, const uint64_t &,
                                   const uint64_t &> &&
             std::is_invocable_r_v<P, F24 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F25 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F26 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F27 &, const uint64_t &,
                                   const uint64_t &> &&
             std::is_invocable_r_v<P, F28 &, const uint64_t &>
  static P instr_rect(P f, F1 &&f0, F2 &&f1, F3 &&f2, F4 &&f3, F5 &&f4, F6 &&f5,
                      P f6, P f7, P f8, P f9, P f10, P f11, P f12, P f13, P f14,
                      P f15, P f16, P f17, P f18, F20 &&f19, F21 &&f20,
                      F22 &&f21, F23 &&f22, F24 &&f23, F25 &&f24, F26 &&f25,
                      F27 &&f26, F28 &&f27, const instr &i) {
    if (std::holds_alternative<instr::NOP>(i.v())) {
      return f;
    } else if (std::holds_alternative<instr::LDM>(i.v())) {
      const auto &[n] = std::get<instr::LDM>(i.v());
      return f0(n);
    } else if (std::holds_alternative<instr::LD>(i.v())) {
      const auto &[r] = std::get<instr::LD>(i.v());
      return f1(r);
    } else if (std::holds_alternative<instr::XCH>(i.v())) {
      const auto &[r] = std::get<instr::XCH>(i.v());
      return f2(r);
    } else if (std::holds_alternative<instr::INC>(i.v())) {
      const auto &[r] = std::get<instr::INC>(i.v());
      return f3(r);
    } else if (std::holds_alternative<instr::ADD>(i.v())) {
      const auto &[r] = std::get<instr::ADD>(i.v());
      return f4(r);
    } else if (std::holds_alternative<instr::SUB>(i.v())) {
      const auto &[r] = std::get<instr::SUB>(i.v());
      return f5(r);
    } else if (std::holds_alternative<instr::IAC>(i.v())) {
      return f6;
    } else if (std::holds_alternative<instr::DAC>(i.v())) {
      return f7;
    } else if (std::holds_alternative<instr::CLC>(i.v())) {
      return f8;
    } else if (std::holds_alternative<instr::STC>(i.v())) {
      return f9;
    } else if (std::holds_alternative<instr::CMC>(i.v())) {
      return f10;
    } else if (std::holds_alternative<instr::CMA>(i.v())) {
      return f11;
    } else if (std::holds_alternative<instr::CLB>(i.v())) {
      return f12;
    } else if (std::holds_alternative<instr::RAL>(i.v())) {
      return f13;
    } else if (std::holds_alternative<instr::RAR>(i.v())) {
      return f14;
    } else if (std::holds_alternative<instr::TCC>(i.v())) {
      return f15;
    } else if (std::holds_alternative<instr::TCS>(i.v())) {
      return f16;
    } else if (std::holds_alternative<instr::DAA>(i.v())) {
      return f17;
    } else if (std::holds_alternative<instr::KBP>(i.v())) {
      return f18;
    } else if (std::holds_alternative<instr::JUN>(i.v())) {
      const auto &[a] = std::get<instr::JUN>(i.v());
      return f19(a);
    } else if (std::holds_alternative<instr::JMS>(i.v())) {
      const auto &[a] = std::get<instr::JMS>(i.v());
      return f20(a);
    } else if (std::holds_alternative<instr::JCN>(i.v())) {
      const auto &[c, a] = std::get<instr::JCN>(i.v());
      return f21(c, a);
    } else if (std::holds_alternative<instr::FIM>(i.v())) {
      const auto &[r, d] = std::get<instr::FIM>(i.v());
      return f22(r, d);
    } else if (std::holds_alternative<instr::SRC>(i.v())) {
      const auto &[r] = std::get<instr::SRC>(i.v());
      return f23(r);
    } else if (std::holds_alternative<instr::FIN>(i.v())) {
      const auto &[r] = std::get<instr::FIN>(i.v());
      return f24(r);
    } else if (std::holds_alternative<instr::JIN>(i.v())) {
      const auto &[r] = std::get<instr::JIN>(i.v());
      return f25(r);
    } else if (std::holds_alternative<instr::ISZ>(i.v())) {
      const auto &[r, a] = std::get<instr::ISZ>(i.v());
      return f26(r, a);
    } else {
      const auto &[d] = std::get<instr::BBL>(i.v());
      return f27(d);
    }
  }

  template <typename P, typename F1, typename F2, typename F3, typename F4,
            typename F5, typename F6, typename F20, typename F21, typename F22,
            typename F23, typename F24, typename F25, typename F26,
            typename F27, typename F28>
  static P instr_rec(P f, F1 &&f0, F2 &&f1, F3 &&f2, F4 &&f3, F5 &&f4, F6 &&f5,
                     P f6, P f7, P f8, P f9, P f10, P f11, P f12, P f13, P f14,
                     P f15, P f16, P f17, P f18, F20 &&f19, F21 &&f20,
                     F22 &&f21, F23 &&f22, F24 &&f23, F25 &&f24, F26 &&f25,
                     F27 &&f26, F28 &&f27, const instr &i) {
    return instr_rect<P>(std::move(f), f0, f1, f2, f3, f4, f5, std::move(f6),
                         std::move(f7), std::move(f8), std::move(f9),
                         std::move(f10), std::move(f11), std::move(f12),
                         std::move(f13), std::move(f14), std::move(f15),
                         std::move(f16), std::move(f17), std::move(f18), f19,
                         f20, f21, f22, f23, f24, f25, f26, f27, i);
  }

  static state execute(const state &s, const instr &i);
  static inline const state sample = state{
      UINT64_C(3),
      List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(
              UINT64_C(2),
              List<uint64_t>::cons(
                  UINT64_C(3),
                  List<uint64_t>::cons(
                      UINT64_C(4),
                      List<uint64_t>::cons(
                          UINT64_C(5),
                          List<uint64_t>::cons(
                              UINT64_C(6),
                              List<uint64_t>::cons(
                                  UINT64_C(7),
                                  List<uint64_t>::cons(
                                      UINT64_C(8),
                                      List<uint64_t>::cons(
                                          UINT64_C(9),
                                          List<uint64_t>::cons(
                                              UINT64_C(10),
                                              List<uint64_t>::cons(
                                                  UINT64_C(11),
                                                  List<uint64_t>::cons(
                                                      UINT64_C(12),
                                                      List<uint64_t>::cons(
                                                          UINT64_C(13),
                                                          List<uint64_t>::cons(
                                                              UINT64_C(14),
                                                              List<uint64_t>::cons(
                                                                  UINT64_C(15),
                                                                  List<uint64_t>::cons(
                                                                      UINT64_C(
                                                                          0),
                                                                      List<
                                                                          uint64_t>::nil())))))))))))))))),
      false, UINT64_C(10),
      List<uint64_t>::cons(
          UINT64_C(20),
          List<uint64_t>::cons(UINT64_C(30), List<uint64_t>::nil())),
      UINT64_C(42),
      List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(
              UINT64_C(2),
              List<uint64_t>::cons(
                  UINT64_C(3),
                  List<uint64_t>::cons(UINT64_C(4), List<uint64_t>::nil()))))};
  static inline const uint64_t add_result =
      execute(sample, instr::add(UINT64_C(4))).ex_acc;
  static inline const uint64_t nop_acc = execute(sample, instr::nop()).ex_acc;
  static inline const uint64_t ldm_result =
      execute(sample, instr::ldm(UINT64_C(5))).ex_acc;
  static inline const uint64_t jun_pc =
      execute(sample, instr::jun(UINT64_C(1024))).ex_pc;
};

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
