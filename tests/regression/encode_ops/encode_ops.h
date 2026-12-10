#pragma once
/// @file

#include "crane_fn.h"
#include "saturating.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <numeric>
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
      if (std::holds_alternative<CLB>(this->v())) {
        return std::make_pair(UINT64_C(240), UINT64_C(0));
      } else if (std::holds_alternative<CMC>(this->v())) {
        return std::make_pair(UINT64_C(243), UINT64_C(0));
      } else if (std::holds_alternative<DAA>(this->v())) {
        return std::make_pair(UINT64_C(251), UINT64_C(0));
      } else if (std::holds_alternative<FIM>(this->v())) {
        const auto &[r, d] = std::get<FIM>(this->v());
        return std::make_pair(32 + crane::saturating_sub(r, r % 2), d % 256);
      } else if (std::holds_alternative<JUN>(this->v())) {
        const auto &[a] = std::get<JUN>(this->v());
        return std::make_pair(64 + a / 256, a % 256);
      } else if (std::holds_alternative<LDM1>(this->v())) {
        const auto &[n] = std::get<LDM1>(this->v());
        return std::make_pair(208 + n % 16, UINT64_C(0));
      } else if (std::holds_alternative<NOP1>(this->v())) {
        return std::make_pair(UINT64_C(0), UINT64_C(0));
      } else if (std::holds_alternative<RDM>(this->v())) {
        return std::make_pair(UINT64_C(233), UINT64_C(0));
      } else if (std::holds_alternative<TCS>(this->v())) {
        return std::make_pair(UINT64_C(249), UINT64_C(0));
      } else if (std::holds_alternative<WPM>(this->v())) {
        return std::make_pair(UINT64_C(227), UINT64_C(0));
      } else {
        return std::make_pair(UINT64_C(228), UINT64_C(0));
      }
    }

    template <typename P, typename F, typename G, typename H>
    P instruction1_rec(P cLB, P cMC, P dAA, F &&fIM, G &&jUN, H &&lDM1, P nOP1,
                       P rDM, P tCS, P wPM, P wR0) const {
      return this->template instruction1_rect<P>(
          std::move(cLB), std::move(cMC), std::move(dAA), fIM, jUN, lDM1,
          std::move(nOP1), std::move(rDM), std::move(tCS), std::move(wPM),
          std::move(wR0));
    }

    template <typename P, typename F, typename G, typename H>
      requires std::is_invocable_r_v<P, F &, const uint64_t &,
                                     const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &> &&
               std::is_invocable_r_v<P, H &, const uint64_t &>
    P instruction1_rect(P cLB, P cMC, P dAA, F &&fIM, G &&jUN, H &&lDM1, P nOP1,
                        P rDM, P tCS, P wPM, P wR0) const {
      if (std::holds_alternative<CLB>(this->v())) {
        return cLB;
      } else if (std::holds_alternative<CMC>(this->v())) {
        return cMC;
      } else if (std::holds_alternative<DAA>(this->v())) {
        return dAA;
      } else if (std::holds_alternative<FIM>(this->v())) {
        const auto &[n, n0] = std::get<FIM>(this->v());
        return fIM(n, n0);
      } else if (std::holds_alternative<JUN>(this->v())) {
        const auto &[n] = std::get<JUN>(this->v());
        return jUN(n);
      } else if (std::holds_alternative<LDM1>(this->v())) {
        const auto &[n] = std::get<LDM1>(this->v());
        return lDM1(n);
      } else if (std::holds_alternative<NOP1>(this->v())) {
        return nOP1;
      } else if (std::holds_alternative<RDM>(this->v())) {
        return rDM;
      } else if (std::holds_alternative<TCS>(this->v())) {
        return tCS;
      } else if (std::holds_alternative<WPM>(this->v())) {
        return wPM;
      } else {
        return wR0;
      }
    }
  };

  static bool pair_in_range(std::pair<uint64_t, uint64_t> p);
  static inline const bool test_encode_bytes_in_range =
      pair_in_range(instruction1::clb().encode1()) &&
      pair_in_range(instruction1::cmc().encode1()) &&
      pair_in_range(instruction1::daa().encode1()) &&
      pair_in_range(instruction1::fim(14, 255).encode1()) &&
      pair_in_range(instruction1::jun(4095).encode1()) &&
      pair_in_range(instruction1::ldm1(15).encode1()) &&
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
      if (std::holds_alternative<NOP2>(this->v())) {
        return std::make_pair(UINT64_C(0), UINT64_C(0));
      }
      const auto &[n] = std::get<LDM2>(this->v());
      return std::make_pair(UINT64_C(13), n % 16);
    }

    template <typename P, typename F>
    P instruction2_rec(P nOP2, F &&lDM2) const {
      return this->template instruction2_rect<P>(std::move(nOP2), lDM2);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P instruction2_rect(P nOP2, F &&lDM2) const {
      if (std::holds_alternative<NOP2>(this->v())) {
        return nOP2;
      }
      const auto &[n] = std::get<LDM2>(this->v());
      return lDM2(n);
    }
  };

  static List<uint64_t> encode_list2(const List<instruction2> &prog);
  static inline const uint64_t test_encode_list_byte_count =
      encode_list2(List<instruction2>::of(
          {instruction2::nop2(), instruction2::ldm2(5),
           instruction2::nop2()}))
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
      if (std::holds_alternative<NOP3>(this->v())) {
        return std::make_pair(UINT64_C(0), UINT64_C(0));
      }
      const auto &[n] = std::get<LDM3>(this->v());
      return std::make_pair(208 + n % 16, UINT64_C(0));
    }

    template <typename P, typename F>
    P instruction3_rec(P nOP3, F &&lDM3) const {
      return this->template instruction3_rect<P>(std::move(nOP3), lDM3);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P instruction3_rect(P nOP3, F &&lDM3) const {
      if (std::holds_alternative<NOP3>(this->v())) {
        return nOP3;
      }
      const auto &[n] = std::get<LDM3>(this->v());
      return lDM3(n);
    }
  };

  static List<uint64_t> encode_list3(const List<instruction3> &prog);
  static inline const uint64_t test_instruction_byte_stream_encode =
      encode_list3(
          List<instruction3>::of({instruction3::nop3(), instruction3::ldm3(3),
                                  instruction3::ldm3(12)}))
          .length();
  static inline const std::pair<std::pair<bool, uint64_t>, uint64_t> t =
      std::make_pair(std::make_pair(test_encode_bytes_in_range,
                                    test_encode_list_byte_count),
                     test_instruction_byte_stream_encode);
};
