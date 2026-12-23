#pragma once
/// @file
/// Where `unit` is erased and where it is `std::monostate`
/// (docs/Design-Principles.md, principle 7). `say` answers `void` and `mk`
/// takes no parameter; `ev`'s field declared `unit` is not stored, and `sig`,
/// with no other field, is an enum; `act`, a local action whose answer nothing
/// reads, answers `void`. The field of `box` is declared `A`, and at
/// `A := unit` it is a `std::monostate`, as is the element of a list. Expected:
/// `t` prints "aabx" and answers 12.

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>

struct UnitErasedWhereCraneDecides {
  struct ev {
    // TYPES
    struct Tick {
      uint64_t a0;
    };

    struct Tock {
      uint64_t a0;
    };

    using variant_t = std::variant<Tick, Tock>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ev() {}

    explicit ev(Tick _v) : v_(std::move(_v)) {}

    explicit ev(Tock _v) : v_(std::move(_v)) {}

    static ev tick(uint64_t a0) { return ev(Tick{a0}); }

    static ev tock(uint64_t a0) { return ev(Tock{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t weigh() const {
      if (std::holds_alternative<Tick>(this->v())) {
        const auto &[n] = std::get<Tick>(this->v());
        return n;
      } else {
        const auto &[n] = std::get<Tock>(this->v());
        return n + 1;
      }
    }

    template <typename P, typename F, typename G>
    P ev_rec(F &&tick, G &&tock) const {
      return this->template ev_rect<P>(tick, tock);
    }

    template <typename P, typename F, typename G>
    P ev_rect(F &&tick, G &&tock) const {
      if (std::holds_alternative<Tick>(this->v())) {
        const auto &[n] = std::get<Tick>(this->v());
        return tick(std::monostate{}, n);
      } else {
        const auto &[n] = std::get<Tock>(this->v());
        return tock(n, std::monostate{});
      }
    }
  };

  enum class Sig { STOP, GO };

  template <typename P, typename F, typename G>
  static P sig_rect(F &&stop, G &&go0, Sig s) {
    switch (s) {
    case Sig::STOP: {
      return stop(std::monostate{});
    }
    case Sig::GO: {
      return go0(std::monostate{});
    }
    default:
      std::unreachable();
    }
  }

  template <typename P, typename F, typename G>
  static P sig_rec(F &&stop, G &&go0, Sig s) {
    return sig_rect<P>(stop, go0, s);
  }

  template <typename A> struct box {
    // DATA
    A a0;
    uint64_t a1;

    // ACCESSORS
    box<A> clone() const { return {a0, a1}; }

    // CREATORS
    static box<A> box0(A a0, uint64_t a1) { return {std::move(a0), a1}; }

    uint64_t held() const {
      const auto &[_, n] = *this;
      return n;
    }

    template <typename T1, typename F> T1 box_rec(F &&box0) const {
      return this->template box_rect<T1>(box0);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &, const uint64_t &>
    T1 box_rect(F &&box0) const {
      const auto &[a, n] = *this;
      return box0(a, n);
    }
  };

  static void say(const std::string &s);
  static ev mk();
  static uint64_t go(Sig s);
  static uint64_t t();
};
