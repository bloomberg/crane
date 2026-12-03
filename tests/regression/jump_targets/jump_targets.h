#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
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

struct JumpTargets {
  struct instr_collection {
    // TYPES
    struct JUN_coll {
      uint64_t a0;
    };

    struct JMS_coll {
      uint64_t a0;
    };

    struct NOP_coll {};

    using variant_t = std::variant<JUN_coll, JMS_coll, NOP_coll>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instr_collection() {}

    explicit instr_collection(JUN_coll _v) : v_(std::move(_v)) {}

    explicit instr_collection(JMS_coll _v) : v_(std::move(_v)) {}

    explicit instr_collection(NOP_coll _v) : v_(_v) {}

    static instr_collection jun_coll(uint64_t a0) {
      return instr_collection(JUN_coll{a0});
    }

    static instr_collection jms_coll(uint64_t a0) {
      return instr_collection(JMS_coll{a0});
    }

    static instr_collection nop_coll() { return instr_collection(NOP_coll{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    std::optional<uint64_t> jump_target_collection() const {
      if (std::holds_alternative<JUN_coll>(this->v())) {
        const auto &[a] = std::get<JUN_coll>(this->v());
        return std::make_optional<uint64_t>(a);
      } else if (std::holds_alternative<JMS_coll>(this->v())) {
        const auto &[a] = std::get<JMS_coll>(this->v());
        return std::make_optional<uint64_t>(a);
      } else {
        return std::optional<uint64_t>();
      }
    }

    template <typename P, typename F, typename G>
    P instr_collection_rec(F &&jUN_coll, G &&jMS_coll, P nOP_coll) const {
      return this->template instr_collection_rect<P>(jUN_coll, jMS_coll,
                                                     std::move(nOP_coll));
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &>
    P instr_collection_rect(F &&jUN_coll, G &&jMS_coll, P nOP_coll) const {
      if (std::holds_alternative<JUN_coll>(this->v())) {
        const auto &[n] = std::get<JUN_coll>(this->v());
        return jUN_coll(n);
      } else if (std::holds_alternative<JMS_coll>(this->v())) {
        const auto &[n] = std::get<JMS_coll>(this->v());
        return jMS_coll(n);
      } else {
        return nOP_coll;
      }
    }
  };

  static List<uint64_t> collect_targets(const List<instr_collection> &prog);
  static inline const uint64_t test_collection =
      collect_targets(List<instr_collection>::of(
          {instr_collection::jun_coll(17), instr_collection::nop_coll(),
           instr_collection::jms_coll(511),
           instr_collection::nop_coll()}))
          .length();

  struct instr_region {
    // TYPES
    struct JUN_reg {
      uint64_t a0;
    };

    struct JMS_reg {
      uint64_t a0;
    };

    struct NOP_reg {};

    using variant_t = std::variant<JUN_reg, JMS_reg, NOP_reg>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instr_region() {}

    explicit instr_region(JUN_reg _v) : v_(std::move(_v)) {}

    explicit instr_region(JMS_reg _v) : v_(std::move(_v)) {}

    explicit instr_region(NOP_reg _v) : v_(_v) {}

    static instr_region jun_reg(uint64_t a0) {
      return instr_region(JUN_reg{a0});
    }

    static instr_region jms_reg(uint64_t a0) {
      return instr_region(JMS_reg{a0});
    }

    static instr_region nop_reg() { return instr_region(NOP_reg{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    std::optional<uint64_t> jump_target_region() const {
      if (std::holds_alternative<JUN_reg>(this->v())) {
        const auto &[a] = std::get<JUN_reg>(this->v());
        return std::make_optional<uint64_t>(a);
      } else if (std::holds_alternative<JMS_reg>(this->v())) {
        const auto &[a] = std::get<JMS_reg>(this->v());
        return std::make_optional<uint64_t>(a);
      } else {
        return std::optional<uint64_t>();
      }
    }

    template <typename P, typename F, typename G>
    P instr_region_rec(F &&jUN_reg, G &&jMS_reg, P nOP_reg) const {
      return this->template instr_region_rect<P>(jUN_reg, jMS_reg,
                                                 std::move(nOP_reg));
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &>
    P instr_region_rect(F &&jUN_reg, G &&jMS_reg, P nOP_reg) const {
      if (std::holds_alternative<JUN_reg>(this->v())) {
        const auto &[n] = std::get<JUN_reg>(this->v());
        return jUN_reg(n);
      } else if (std::holds_alternative<JMS_reg>(this->v())) {
        const auto &[n] = std::get<JMS_reg>(this->v());
        return jMS_reg(n);
      } else {
        return nOP_reg;
      }
    }
  };

  struct layout {
    uint64_t base_;
    uint64_t code_;
  };

  static bool addr_in_region(uint64_t addr, const layout &l);
  static bool in_layout(const layout &l, const instr_region &i);
  static inline const bool test_region_check =
      in_layout(layout{16, 32}, instr_region::jun_reg(40));

  struct instr_jms {
    // TYPES
    struct JUN_jms {
      uint64_t a0;
    };

    struct JMS_jms {
      uint64_t a0;
    };

    struct NOP_jms {};

    using variant_t = std::variant<JUN_jms, JMS_jms, NOP_jms>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instr_jms() {}

    explicit instr_jms(JUN_jms _v) : v_(std::move(_v)) {}

    explicit instr_jms(JMS_jms _v) : v_(std::move(_v)) {}

    explicit instr_jms(NOP_jms _v) : v_(_v) {}

    static instr_jms jun_jms(uint64_t a0) { return instr_jms(JUN_jms{a0}); }

    static instr_jms jms_jms(uint64_t a0) { return instr_jms(JMS_jms{a0}); }

    static instr_jms nop_jms() { return instr_jms(NOP_jms{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    std::optional<uint64_t> jump_target_jms() const {
      if (std::holds_alternative<JUN_jms>(this->v())) {
        const auto &[a] = std::get<JUN_jms>(this->v());
        return std::make_optional<uint64_t>(a);
      } else if (std::holds_alternative<JMS_jms>(this->v())) {
        const auto &[a] = std::get<JMS_jms>(this->v());
        return std::make_optional<uint64_t>(a);
      } else {
        return std::optional<uint64_t>();
      }
    }

    template <typename P, typename F, typename G>
    P instr_jms_rec(F &&jUN_jms, G &&jMS_jms, P nOP_jms) const {
      return this->template instr_jms_rect<P>(jUN_jms, jMS_jms,
                                              std::move(nOP_jms));
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &>
    P instr_jms_rect(F &&jUN_jms, G &&jMS_jms, P nOP_jms) const {
      if (std::holds_alternative<JUN_jms>(this->v())) {
        const auto &[n] = std::get<JUN_jms>(this->v());
        return jUN_jms(n);
      } else if (std::holds_alternative<JMS_jms>(this->v())) {
        const auto &[n] = std::get<JMS_jms>(this->v());
        return jMS_jms(n);
      } else {
        return nOP_jms;
      }
    }
  };

  static uint64_t option_nat_or_zero(std::optional<uint64_t> o);
  static inline const uint64_t test_jms =
      option_nat_or_zero(instr_jms::jms_jms(144).jump_target_jms());

  struct instr_jun {
    // TYPES
    struct JUN_jun {
      uint64_t a0;
    };

    struct JMS_jun {
      uint64_t a0;
    };

    struct NOP_jun {};

    using variant_t = std::variant<JUN_jun, JMS_jun, NOP_jun>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instr_jun() {}

    explicit instr_jun(JUN_jun _v) : v_(std::move(_v)) {}

    explicit instr_jun(JMS_jun _v) : v_(std::move(_v)) {}

    explicit instr_jun(NOP_jun _v) : v_(_v) {}

    static instr_jun jun_jun(uint64_t a0) { return instr_jun(JUN_jun{a0}); }

    static instr_jun jms_jun(uint64_t a0) { return instr_jun(JMS_jun{a0}); }

    static instr_jun nop_jun() { return instr_jun(NOP_jun{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    std::optional<uint64_t> jump_target_jun() const {
      if (std::holds_alternative<JUN_jun>(this->v())) {
        const auto &[a] = std::get<JUN_jun>(this->v());
        return std::make_optional<uint64_t>(a);
      } else if (std::holds_alternative<JMS_jun>(this->v())) {
        const auto &[a] = std::get<JMS_jun>(this->v());
        return std::make_optional<uint64_t>(a);
      } else {
        return std::optional<uint64_t>();
      }
    }

    template <typename P, typename F, typename G>
    P instr_jun_rec(F &&jUN_jun, G &&jMS_jun, P nOP_jun) const {
      return this->template instr_jun_rect<P>(jUN_jun, jMS_jun,
                                              std::move(nOP_jun));
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &>
    P instr_jun_rect(F &&jUN_jun, G &&jMS_jun, P nOP_jun) const {
      if (std::holds_alternative<JUN_jun>(this->v())) {
        const auto &[n] = std::get<JUN_jun>(this->v());
        return jUN_jun(n);
      } else if (std::holds_alternative<JMS_jun>(this->v())) {
        const auto &[n] = std::get<JMS_jun>(this->v());
        return jMS_jun(n);
      } else {
        return nOP_jun;
      }
    }
  };

  static uint64_t target_default(std::optional<uint64_t> o);
  static inline const uint64_t test_jun =
      target_default(instr_jun::jun_jun(511).jump_target_jun());
  static inline const std::pair<std::pair<std::pair<uint64_t, bool>, uint64_t>,
                                uint64_t> t = std::make_pair(
      std::make_pair(std::make_pair(test_collection, test_region_check),
                     test_jms),
      test_jun);
};
