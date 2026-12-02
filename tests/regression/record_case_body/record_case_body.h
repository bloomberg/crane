#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct RecordCaseBody {
  struct Rec {
    uint64_t f1;
    uint64_t f2;
    uint64_t f3;
  };

  static uint64_t case_in_body(const Rec &r);
  static uint64_t helper(uint64_t n);
  static uint64_t fix_in_body(const Rec &r);
  static uint64_t let_in_body(const Rec &r);
  static uint64_t apply_nonfld(const Rec &r);
  static uint64_t conditional_body(const Rec &r, bool flag);
  static uint64_t outer_ref(uint64_t x, const Rec &r);
  static uint64_t lambda_body(const Rec &r, uint64_t n);

  struct RecRec {
    Rec inner;
    uint64_t outer_field;
  };

  static uint64_t nested_record_match(const RecRec &rr);
  static constexpr uint64_t global_const = 42;
  static uint64_t global_in_body(const Rec &r);
  static uint64_t guarded_body(const Rec &r);
  static Rec constructor_body(const Rec &r);

  template <typename A> struct list {
    // TYPES
    struct Nil {};

    struct Cons {
      A a0;
      std::shared_ptr<list<A>> a1;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    list() {}

    explicit list(Nil _v) : v_(_v) {}

    explicit list(Cons _v) : v_(std::move(_v)) {}

    static list<A> nil() { return list<A>(Nil{}); }

    static list<A> cons(A a0, crane::shared_child_slot<list<A>> a1) {
      return list<A>(Cons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~list() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<list<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<list<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    list(const list &) = default;
    list &operator=(const list &) = default;
    list(list &&) = default;
    list &operator=(list &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F1>
  static P list_rect(P f, F1 &&f0, const list<A> &l) {
    if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
      return f;
    } else {
      const auto &[y, l0] = std::get<typename list<A>::Cons>(l.v());
      return f0(y, *l0, list_rect<A, P>(std::move(f), f0, *l0));
    }
  }

  template <typename A, typename P, typename F1>
  static P list_rec(P f, F1 &&f0, const list<A> &l) {
    return list_rect<A, P>(std::move(f), f0, l);
  }

  static uint64_t sum_list(const list<uint64_t> &l);
  static uint64_t list_in_body(const Rec &r);
  static inline const uint64_t test1 =
      case_in_body(Rec{UINT64_C(1), UINT64_C(2), UINT64_C(3)});
  static inline const uint64_t test2 =
      fix_in_body(Rec{UINT64_C(4), UINT64_C(5), UINT64_C(6)});
  static inline const uint64_t test3 =
      let_in_body(Rec{UINT64_C(0), UINT64_C(1), UINT64_C(2)});
};
