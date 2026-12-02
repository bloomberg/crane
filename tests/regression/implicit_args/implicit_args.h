#pragma once
/// @file
/// Test implicit arguments

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct ImplicitArgs {
  template <typename A> static A id(A x) { return x; }

  template <typename A, typename B> static A fst_of(A x, const B &) {
    return x;
  }

  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<B, F0 &, const A &>
  static B apply(F0 &&f, const A &x) {
    return f(x);
  }

  template <typename A, typename B, typename C, typename F0, typename F1>
    requires std::is_invocable_r_v<C, F0 &, B> &&
             std::is_invocable_r_v<B, F1 &, const A &>
  static C compose(F0 &&g, F1 &&f, const A &x) {
    return g(f(x));
  }

  template <typename A> struct mylist {
    // TYPES
    struct Mynil {};

    struct Mycons {
      A a0;
      std::shared_ptr<mylist<A>> a1;
    };

    using variant_t = std::variant<Mynil, Mycons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mylist() {}

    explicit mylist(Mynil _v) : v_(_v) {}

    explicit mylist(Mycons _v) : v_(std::move(_v)) {}

    static mylist<A> mynil() { return mylist<A>(Mynil{}); }

    static mylist<A> mycons(A a0, crane::shared_child_slot<mylist<A>> a1) {
      return mylist<A>(Mycons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~mylist() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<mylist<A>> {
        if (auto *_alt = std::get_if<Mycons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<mylist<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    mylist(const mylist &) = default;
    mylist &operator=(const mylist &) = default;
    mylist(mylist &&) = default;
    mylist &operator=(mylist &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F1>
  static P mylist_rect(P f, F1 &&f0, const mylist<A> &m) {
    if (std::holds_alternative<typename mylist<A>::Mynil>(m.v())) {
      return f;
    } else {
      const auto &[y, m0] = std::get<typename mylist<A>::Mycons>(m.v());
      return f0(y, *m0, mylist_rect<A, P>(std::move(f), f0, *m0));
    }
  }

  template <typename A, typename P, typename F1>
  static P mylist_rec(P f, F1 &&f0, const mylist<A> &m) {
    return mylist_rect<A, P>(std::move(f), f0, m);
  }

  template <typename A> static uint64_t length(const mylist<A> &l) {
    if (std::holds_alternative<typename mylist<A>::Mynil>(l.v())) {
      return 0;
    } else {
      const auto &[_, rest] = std::get<typename mylist<A>::Mycons>(l.v());
      return 1 + length<A>(*rest);
    }
  }

  static inline const uint64_t explicit_id = id<uint64_t>(UINT64_C(5));
  static inline const uint64_t explicit_fst =
      fst_of<uint64_t, bool>(UINT64_C(3), true);
  static uint64_t add_one(uint64_t m);
  static uint64_t double_nat(uint64_t n);
  static uint64_t add_implicit(uint64_t n, uint64_t m);
  static inline const uint64_t use_add_implicit = add_implicit(5, 3);
  static uint64_t scale(uint64_t n, uint64_t m);
  static inline const uint64_t use_scale = scale(3, 7);
  static uint64_t combine(uint64_t a, uint64_t b, uint64_t x);
  static inline const uint64_t use_combine = combine(2, 3, 4);

  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, uint64_t &>
  static uint64_t apply_implicit(F0 &&f, uint64_t x) {
    return f(x);
  }

  static inline const uint64_t use_apply_implicit =
      apply_implicit([](uint64_t _x0) -> uint64_t { return 1 + _x0; }, 5);
  static uint64_t with_base(uint64_t n, uint64_t m);
  static uint64_t from_zero(uint64_t offset);
  static uint64_t from_ten(uint64_t offset);
  static inline const uint64_t use_from_zero = from_zero(5);
  static inline const uint64_t use_from_ten = from_ten(5);

  template <typename A> static A head_or(A default_, const mylist<A> &l) {
    if (std::holds_alternative<typename mylist<A>::Mynil>(l.v())) {
      return default_;
    } else {
      const auto &[x, _] = std::get<typename mylist<A>::Mycons>(l.v());
      return x;
    }
  }

  static inline const uint64_t use_head_empty =
      head_or<uint64_t>(UINT64_C(0), mylist<uint64_t>::mynil());
  static inline const uint64_t use_head_nonempty = head_or<uint64_t>(
      UINT64_C(0),
      mylist<uint64_t>::mycons(UINT64_C(7), mylist<uint64_t>::mynil()));
  static uint64_t sum_with_init(uint64_t init, const mylist<uint64_t> &l);
  static inline const uint64_t use_sum_init = sum_with_init(
      5, mylist<uint64_t>::mycons(
             UINT64_C(1),
             mylist<uint64_t>::mycons(UINT64_C(2), mylist<uint64_t>::mynil())));
  static uint64_t nested_implicits(uint64_t a, uint64_t b, uint64_t c);
  static inline const uint64_t use_nested = nested_implicits(1, 2, 3);
  static uint64_t choose_branch(bool flag, uint64_t t, uint64_t f);
  static inline const uint64_t use_choose_true = choose_branch(true, 7, 3);
  static inline const uint64_t use_choose_false = choose_branch(false, 7, 3);
  static inline const uint64_t test_id = id<uint64_t>(UINT64_C(5));
  static inline const uint64_t test_fst =
      fst_of<uint64_t, uint64_t>(UINT64_C(3), UINT64_C(7));
  static inline const uint64_t test_apply =
      apply<uint64_t, uint64_t>(double_nat, UINT64_C(5));
  static inline const uint64_t test_compose =
      compose<uint64_t, uint64_t, uint64_t>(
          double_nat,
          [](uint64_t _x0) -> uint64_t { return 1 + _x0; },
          UINT64_C(3));
  static inline const uint64_t test_length =
      length<uint64_t>(
          mylist<uint64_t>::mycons(
              UINT64_C(1),
              mylist<uint64_t>::mycons(
                  UINT64_C(2), mylist<uint64_t>::mycons(
                                   UINT64_C(3), mylist<uint64_t>::mynil()))));
  static inline const uint64_t test_explicit_id = explicit_id;
  static inline const uint64_t test_explicit_fst = explicit_fst;
  static inline const uint64_t test_add_implicit = use_add_implicit;
  static inline const uint64_t test_scale = use_scale;
  static inline const uint64_t test_combine = use_combine;
  static inline const uint64_t test_apply_implicit = use_apply_implicit;
  static inline const uint64_t test_from_zero = use_from_zero;
  static inline const uint64_t test_from_ten = use_from_ten;
  static inline const uint64_t test_head_empty = use_head_empty;
  static inline const uint64_t test_head_nonempty = use_head_nonempty;
  static inline const uint64_t test_sum_init = use_sum_init;
  static inline const uint64_t test_nested = use_nested;
  static inline const uint64_t test_choose_true = use_choose_true;
  static inline const uint64_t test_choose_false = use_choose_false;
};
