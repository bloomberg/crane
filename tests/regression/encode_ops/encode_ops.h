#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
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

struct EncodeOps {
  struct instruction1 {
    // TYPES
    struct CLB {};

    struct CMC {};

    struct DAA {};

    struct FIM {
      uint64_t a0;
      uint64_t a1;
    };

    struct JUN {
      uint64_t a0;
    };

    struct LDM1 {
      uint64_t a0;
    };

    struct NOP1 {};

    struct RDM {};

    struct TCS {};

    struct WPM {};

    struct WR0 {};

    using variant_t =
        std::variant<CLB, CMC, DAA, FIM, JUN, LDM1, NOP1, RDM, TCS, WPM, WR0>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instruction1() {}

    explicit instruction1(CLB _v) : v_(_v) {}

    explicit instruction1(CMC _v) : v_(_v) {}

    explicit instruction1(DAA _v) : v_(_v) {}

    explicit instruction1(FIM _v) : v_(std::move(_v)) {}

    explicit instruction1(JUN _v) : v_(std::move(_v)) {}

    explicit instruction1(LDM1 _v) : v_(std::move(_v)) {}

    explicit instruction1(NOP1 _v) : v_(_v) {}

    explicit instruction1(RDM _v) : v_(_v) {}

    explicit instruction1(TCS _v) : v_(_v) {}

    explicit instruction1(WPM _v) : v_(_v) {}

    explicit instruction1(WR0 _v) : v_(_v) {}

    static instruction1 clb() { return instruction1(CLB{}); }

    static instruction1 cmc() { return instruction1(CMC{}); }

    static instruction1 daa() { return instruction1(DAA{}); }

    static instruction1 fim(uint64_t a0, uint64_t a1) {
      return instruction1(FIM{a0, a1});
    }

    static instruction1 jun(uint64_t a0) { return instruction1(JUN{a0}); }

    static instruction1 ldm1(uint64_t a0) { return instruction1(LDM1{a0}); }

    static instruction1 nop1() { return instruction1(NOP1{}); }

    static instruction1 rdm() { return instruction1(RDM{}); }

    static instruction1 tcs() { return instruction1(TCS{}); }

    static instruction1 wpm() { return instruction1(WPM{}); }

    static instruction1 wr0() { return instruction1(WR0{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    std::pair<uint64_t, uint64_t> encode1() const {
      if (std::holds_alternative<instruction1::CLB>(this->v())) {
        return std::make_pair(UINT64_C(240), UINT64_C(0));
      } else if (std::holds_alternative<instruction1::CMC>(this->v())) {
        return std::make_pair(UINT64_C(243), UINT64_C(0));
      } else if (std::holds_alternative<instruction1::DAA>(this->v())) {
        return std::make_pair(UINT64_C(251), UINT64_C(0));
      } else if (std::holds_alternative<instruction1::FIM>(this->v())) {
        const auto &[r, d] = std::get<instruction1::FIM>(this->v());
        return std::make_pair(32 + std::sub_sat(r, r % 2), d % 256);
      } else if (std::holds_alternative<instruction1::JUN>(this->v())) {
        const auto &[a] = std::get<instruction1::JUN>(this->v());
        return std::make_pair(64 + a / 256, a % 256);
      } else if (std::holds_alternative<instruction1::LDM1>(this->v())) {
        const auto &[n] = std::get<instruction1::LDM1>(this->v());
        return std::make_pair(208 + n % 16, UINT64_C(0));
      } else if (std::holds_alternative<instruction1::NOP1>(this->v())) {
        return std::make_pair(UINT64_C(0), UINT64_C(0));
      } else if (std::holds_alternative<instruction1::RDM>(this->v())) {
        return std::make_pair(UINT64_C(233), UINT64_C(0));
      } else if (std::holds_alternative<instruction1::TCS>(this->v())) {
        return std::make_pair(UINT64_C(249), UINT64_C(0));
      } else if (std::holds_alternative<instruction1::WPM>(this->v())) {
        return std::make_pair(UINT64_C(227), UINT64_C(0));
      } else {
        return std::make_pair(UINT64_C(228), UINT64_C(0));
      }
    }

    template <typename P, typename F3, typename F4, typename F5>
    P instruction1_rec(P f, P f0, P f1, F3 &&f2, F4 &&f3, F5 &&f4, P f5, P f6,
                       P f7, P f8, P f9) const {
      return this->template instruction1_rect<P>(
          std::move(f), std::move(f0), std::move(f1), f2, f3, f4, std::move(f5),
          std::move(f6), std::move(f7), std::move(f8), std::move(f9));
    }

    template <typename P, typename F3, typename F4, typename F5>
      requires std::is_invocable_r_v<P, F3 &, const uint64_t &,
                                     const uint64_t &> &&
               std::is_invocable_r_v<P, F4 &, const uint64_t &> &&
               std::is_invocable_r_v<P, F5 &, const uint64_t &>
    P instruction1_rect(P f, P f0, P f1, F3 &&f2, F4 &&f3, F5 &&f4, P f5, P f6,
                        P f7, P f8, P f9) const {
      if (std::holds_alternative<instruction1::CLB>(this->v())) {
        return f;
      } else if (std::holds_alternative<instruction1::CMC>(this->v())) {
        return f0;
      } else if (std::holds_alternative<instruction1::DAA>(this->v())) {
        return f1;
      } else if (std::holds_alternative<instruction1::FIM>(this->v())) {
        const auto &[n, n0] = std::get<instruction1::FIM>(this->v());
        return f2(n, n0);
      } else if (std::holds_alternative<instruction1::JUN>(this->v())) {
        const auto &[n] = std::get<instruction1::JUN>(this->v());
        return f3(n);
      } else if (std::holds_alternative<instruction1::LDM1>(this->v())) {
        const auto &[n] = std::get<instruction1::LDM1>(this->v());
        return f4(n);
      } else if (std::holds_alternative<instruction1::NOP1>(this->v())) {
        return f5;
      } else if (std::holds_alternative<instruction1::RDM>(this->v())) {
        return f6;
      } else if (std::holds_alternative<instruction1::TCS>(this->v())) {
        return f7;
      } else if (std::holds_alternative<instruction1::WPM>(this->v())) {
        return f8;
      } else {
        return f9;
      }
    }
  };

  static bool pair_in_range(std::pair<uint64_t, uint64_t> p);
  static inline const bool test_encode_bytes_in_range =
      pair_in_range(instruction1::clb().encode1()) &&
      pair_in_range(instruction1::cmc().encode1()) &&
      pair_in_range(instruction1::daa().encode1()) &&
      pair_in_range(instruction1::fim(UINT64_C(14), UINT64_C(255)).encode1()) &&
      pair_in_range(instruction1::jun(UINT64_C(4095)).encode1()) &&
      pair_in_range(instruction1::ldm1(UINT64_C(15)).encode1()) &&
      pair_in_range(instruction1::nop1().encode1()) &&
      pair_in_range(instruction1::rdm().encode1()) &&
      pair_in_range(instruction1::tcs().encode1()) &&
      pair_in_range(instruction1::wpm().encode1()) &&
      pair_in_range(instruction1::wr0().encode1());

  struct instruction2 {
    // TYPES
    struct NOP2 {};

    struct LDM2 {
      uint64_t a0;
    };

    using variant_t = std::variant<NOP2, LDM2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instruction2() {}

    explicit instruction2(NOP2 _v) : v_(_v) {}

    explicit instruction2(LDM2 _v) : v_(std::move(_v)) {}

    static instruction2 nop2() { return instruction2(NOP2{}); }

    static instruction2 ldm2(uint64_t a0) { return instruction2(LDM2{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    std::pair<uint64_t, uint64_t> encode2() const {
      if (std::holds_alternative<instruction2::NOP2>(this->v())) {
        return std::make_pair(UINT64_C(0), UINT64_C(0));
      } else {
        const auto &[n] = std::get<instruction2::LDM2>(this->v());
        return std::make_pair(UINT64_C(13), n % 16);
      }
    }

    template <typename P, typename F1> P instruction2_rec(P f, F1 &&f0) const {
      return this->template instruction2_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1>
      requires std::is_invocable_r_v<P, F1 &, const uint64_t &>
    P instruction2_rect(P f, F1 &&f0) const {
      if (std::holds_alternative<instruction2::NOP2>(this->v())) {
        return f;
      } else {
        const auto &[n] = std::get<instruction2::LDM2>(this->v());
        return f0(n);
      }
    }
  };

  static List<uint64_t> encode_list2(const List<instruction2> &prog);
  static inline const uint64_t test_encode_list_byte_count =
      encode_list2(List<instruction2>::cons(
          instruction2::nop2(),
          List<instruction2>::cons(
              instruction2::ldm2(UINT64_C(5)),
              List<instruction2>::cons(instruction2::nop2(),
                                       List<instruction2>::nil()))))
          .length();

  struct instruction3 {
    // TYPES
    struct NOP3 {};

    struct LDM3 {
      uint64_t a0;
    };

    using variant_t = std::variant<NOP3, LDM3>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instruction3() {}

    explicit instruction3(NOP3 _v) : v_(_v) {}

    explicit instruction3(LDM3 _v) : v_(std::move(_v)) {}

    static instruction3 nop3() { return instruction3(NOP3{}); }

    static instruction3 ldm3(uint64_t a0) { return instruction3(LDM3{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    std::pair<uint64_t, uint64_t> encode3() const {
      if (std::holds_alternative<instruction3::NOP3>(this->v())) {
        return std::make_pair(UINT64_C(0), UINT64_C(0));
      } else {
        const auto &[n] = std::get<instruction3::LDM3>(this->v());
        return std::make_pair(208 + n % 16, UINT64_C(0));
      }
    }

    template <typename P, typename F1> P instruction3_rec(P f, F1 &&f0) const {
      return this->template instruction3_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1>
      requires std::is_invocable_r_v<P, F1 &, const uint64_t &>
    P instruction3_rect(P f, F1 &&f0) const {
      if (std::holds_alternative<instruction3::NOP3>(this->v())) {
        return f;
      } else {
        const auto &[n] = std::get<instruction3::LDM3>(this->v());
        return f0(n);
      }
    }
  };

  static List<uint64_t> encode_list3(const List<instruction3> &prog);
  static inline const uint64_t test_instruction_byte_stream_encode =
      encode_list3(List<instruction3>::cons(
          instruction3::nop3(),
          List<instruction3>::cons(
              instruction3::ldm3(UINT64_C(3)),
              List<instruction3>::cons(instruction3::ldm3(UINT64_C(12)),
                                       List<instruction3>::nil()))))
          .length();
  static inline const std::pair<std::pair<bool, uint64_t>, uint64_t> t =
      std::make_pair(std::make_pair(test_encode_bytes_in_range,
                                    test_encode_list_byte_count),
                     test_instruction_byte_stream_encode);
};
