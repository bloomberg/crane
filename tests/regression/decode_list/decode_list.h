#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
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

struct DecodeList {
  struct instruction {
    // TYPES
    struct NOP {};

    struct LDM {
      uint64_t a0;
    };

    using variant_t = std::variant<NOP, LDM>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instruction() {}

    explicit instruction(NOP _v) : v_(_v) {}

    explicit instruction(LDM _v) : v_(std::move(_v)) {}

    static instruction nop() { return instruction(NOP{}); }

    static instruction ldm(uint64_t a0) { return instruction(LDM{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F1>
    requires std::is_invocable_r_v<P, F1 &, const uint64_t &>
  static P instruction_rect(P f, F1 &&f0, const instruction &i) {
    if (std::holds_alternative<instruction::NOP>(i.v())) {
      return f;
    } else {
      const auto &[n] = std::get<instruction::LDM>(i.v());
      return f0(n);
    }
  }

  template <typename P, typename F1>
  static P instruction_rec(P f, F1 &&f0, const instruction &i) {
    return instruction_rect<P>(std::move(f), f0, i);
  }

  static instruction decode(uint64_t b1, uint64_t b2);
  static List<instruction> decode_list(const List<uint64_t> &bytes);
  static inline const uint64_t t_empty =
      decode_list(List<uint64_t>::nil()).length();
  static inline const uint64_t t_odd_tail = []() {
    auto &&_sv = decode_list(List<uint64_t>::cons(
        UINT64_C(0),
        List<uint64_t>::cons(
            UINT64_C(99),
            List<uint64_t>::cons(UINT64_C(42), List<uint64_t>::nil()))));
    if (std::holds_alternative<List<instruction>::Nil>(_sv.v())) {
      return UINT64_C(0);
    } else {
      const auto &[i, l] = std::get<List<instruction>::Cons>(_sv.v());
      if (std::holds_alternative<instruction::NOP>(i.v())) {
        auto &&_sv = *l;
        if (std::holds_alternative<List<instruction>::Nil>(_sv.v())) {
          return UINT64_C(1);
        } else {
          return UINT64_C(0);
        }
      } else {
        return UINT64_C(0);
      }
    }
  }();
  static inline const uint64_t t_pair_count =
      decode_list(List<uint64_t>::cons(
          UINT64_C(0),
          List<uint64_t>::cons(
              UINT64_C(1),
              List<uint64_t>::cons(
                  UINT64_C(2),
                  List<uint64_t>::cons(UINT64_C(3),
                                       List<uint64_t>::nil())))))
          .length();
  static inline const uint64_t t_single_pair =
      decode_list(List<uint64_t>::cons(
          UINT64_C(0),
          List<uint64_t>::cons(UINT64_C(7), List<uint64_t>::nil())))
          .length();
};
