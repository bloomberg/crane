#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct TailrecReorderProbe {
  /// Custom list to control exact code generation.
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

    template <typename CraneU>
    mylist(const mylist<CraneU> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename mylist<CraneU>::Mynil>(
                    _other.v())) {
              return Mynil{};
            } else {
              const auto &[a0, a1] =
                  std::get<typename mylist<CraneU>::Mycons>(_other.v());
              return Mycons{
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const CraneU &>) {
                      return crane_convert<A>(a0);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  a1 ? std::make_shared<mylist<A>>(
                           crane_convert<mylist<A>>(*a1))
                     : nullptr};
            }
          }()) {}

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
    // Explicit stack for the non-tail recursion of mylist_rect.
    struct _call {
      const mylist<A> *m;
    };

    struct _after_mylist_rect {
      A y;
      std::shared_ptr<mylist<A>> m0;
    };

    using _frame = std::variant<_call, _after_mylist_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const mylist<A> &m = *m_ptr;
        if (std::holds_alternative<typename mylist<A>::Mynil>(m.v())) {
          _result = f;
        } else {
          const auto &[y, m0] = std::get<typename mylist<A>::Mycons>(m.v());
          _stack.emplace_back(_after_mylist_rect{y, m0});
          _stack.emplace_back(_call{m0.get()});
        }
      } else {
        auto [y, m0] = std::move(std::get<_after_mylist_rect>(_popped));
        _stack.pop_back();
        _result = f0(y, *m0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename P, typename F1>
  static P mylist_rec(P f, F1 &&f0, const mylist<A> &m) {
    return mylist_rect<A, P>(std::move(f), f0, m);
  }

  /// Tail-recursive reverse via accumulator.
  ///
  /// BUG HYPOTHESIS: When loopified, the assignments to loop variables `l := t`
  /// and `acc := mycons h acc` must happen in the right order. If `l := t`
  /// fires first, the old list node may be freed (when use_count drops to 0),
  /// making `h` a dangling reference in the subsequent `mycons h acc`
  /// construction.
  ///
  /// This is a potential evaluation-order / use-after-free bug in the loopify
  /// pass.
  template <typename A>
  static mylist<A> my_rev_append(const mylist<A> &l, mylist<A> acc) {
    // Tail recursion as a loop.
    mylist<A> cur_acc = std::move(acc);
    const mylist<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename mylist<A>::Mynil>(cur_l->v())) {
        return cur_acc;
      } else {
        const auto &[h, t] = std::get<typename mylist<A>::Mycons>(cur_l->v());
        cur_acc = mylist<A>::mycons(h, std::move(cur_acc));
        cur_l = t.get();
      }
    }
  }

  template <typename A> static mylist<A> my_reverse(const mylist<A> &l) {
    return my_rev_append<A>(l, mylist<A>::mynil());
  }

  /// Variant: TWO arguments depend on pattern-matched fields.
  /// `l := t, acc1 := mycons h acc1, acc2 := mycons (h+1) acc2` Both acc1 and
  /// acc2 need `h` from the OLD @p l.
  static std::pair<mylist<uint64_t>, mylist<uint64_t>>
  dual_accum(const mylist<uint64_t> &l, const mylist<uint64_t> &acc1,
             const mylist<uint64_t> &acc2);

  template <typename A, typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, A &>
  static uint64_t mylist_sum(F0 &&f, const mylist<A> &l) {
    // Explicit stack for the non-tail recursion of mylist_sum.
    struct _call {
      const mylist<A> *l;
    };

    struct _after_mylist_sum {
      A h;
    };

    using _frame = std::variant<_call, _after_mylist_sum>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const mylist<A> &l = *l_ptr;
        if (std::holds_alternative<typename mylist<A>::Mynil>(l.v())) {
          _result = 0;
        } else {
          const auto &[h, t] = std::get<typename mylist<A>::Mycons>(l.v());
          _stack.emplace_back(_after_mylist_sum{h});
          _stack.emplace_back(_call{t.get()});
        }
      } else {
        auto [h] = std::move(std::get<_after_mylist_sum>(_popped));
        _stack.pop_back();
        _result = f(h) + _result;
      }
    }
    return _result;
  }

  static inline const uint64_t test_rev =
      mylist_sum<uint64_t>(
          [](uint64_t x) { return x; },
          my_reverse<uint64_t>(mylist<uint64_t>::mycons(
              UINT64_C(1),
              mylist<uint64_t>::mycons(
                  UINT64_C(2), mylist<uint64_t>::mycons(
                                   UINT64_C(3), mylist<uint64_t>::mynil())))));
  static inline const uint64_t test_dual = []() -> uint64_t {
    auto [a, b] = dual_accum(
        mylist<uint64_t>::mycons(
            UINT64_C(10),
            mylist<uint64_t>::mycons(
                UINT64_C(20), mylist<uint64_t>::mycons(
                                  UINT64_C(30), mylist<uint64_t>::mynil()))),
        mylist<uint64_t>::mynil(), mylist<uint64_t>::mynil());
    return mylist_sum<uint64_t>([](uint64_t x) { return x; }, a) +
           mylist_sum<uint64_t>([](uint64_t x) { return x; }, b);
  }();
  /// Tail-recursive function where the recursive argument is a COMPLEX
  /// expression involving multiple pattern variables.
  static mylist<uint64_t> weave(mylist<uint64_t> l1, mylist<uint64_t> l2,
                                const mylist<uint64_t> &acc);
  static inline const uint64_t test_weave = mylist_sum<uint64_t>(
      [](uint64_t x) { return x; },
      weave(
          mylist<uint64_t>::mycons(
              UINT64_C(1),
              mylist<uint64_t>::mycons(UINT64_C(3), mylist<uint64_t>::mynil())),
          mylist<uint64_t>::mycons(
              UINT64_C(2),
              mylist<uint64_t>::mycons(UINT64_C(4), mylist<uint64_t>::mynil())),
          mylist<uint64_t>::mynil()));
};
