#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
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

struct ProgramTargetsRegionScan {
  struct instruction {
    // TYPES
    struct JUN {
      uint64_t a0;
    };

    struct JMS {
      uint64_t a0;
    };

    struct NOP {};

    using variant_t = std::variant<JUN, JMS, NOP>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instruction() {}

    explicit instruction(JUN _v) : v_(std::move(_v)) {}

    explicit instruction(JMS _v) : v_(std::move(_v)) {}

    explicit instruction(NOP _v) : v_(_v) {}

    static instruction jun(uint64_t a0) { return instruction(JUN{a0}); }

    static instruction jms(uint64_t a0) { return instruction(JMS{a0}); }

    static instruction nop() { return instruction(NOP{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &>
  static P instruction_rect(F &&jUN, G &&jMS, P nOP, const instruction &i) {
    if (std::holds_alternative<instruction::JUN>(i.v())) {
      const auto &[n] = std::get<instruction::JUN>(i.v());
      return jUN(n);
    } else if (std::holds_alternative<instruction::JMS>(i.v())) {
      const auto &[n] = std::get<instruction::JMS>(i.v());
      return jMS(n);
    } else {
      return nOP;
    }
  }

  template <typename P, typename F, typename G>
  static P instruction_rec(F &&jUN, G &&jMS, P nOP, const instruction &i) {
    return instruction_rect<P>(jUN, jMS, std::move(nOP), i);
  }

  struct layout {
    uint64_t base_addr;
    uint64_t code_size;
  };

  static std::optional<uint64_t> jump_target(const instruction &i);
  static bool addr_in_regionb(uint64_t addr, const layout &l);
  static bool target_in_layoutb(const layout &l, const instruction &i);
  static bool program_targets_okb(const List<instruction> &prog,
                                  const layout &l);
  static inline const uint64_t t = []() {
    layout l = layout{200, 20};
    List<instruction> p = List<instruction>::of(
        {instruction::nop(), instruction::jun(205), instruction::jms(218)});
    if (program_targets_okb(p, l)) {
      return UINT64_C(1);
    } else {
      return UINT64_C(0);
    }
  }();
};
