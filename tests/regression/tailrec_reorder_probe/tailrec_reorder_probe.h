#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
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

    template <typename U>
    explicit mylist(crane::source_node<mylist<U>> _node)
        : v_([&](const mylist<U> &_other) -> variant_t {
            if (std::holds_alternative<typename mylist<U>::Mynil>(_other.v())) {
              return Mynil{};
            } else {
              const auto &[a0, a1] =
                  std::get<typename mylist<U>::Mycons>(_other.v());
              return Mycons{
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const U &>) {
                      return crane_convert<A>(a0);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  nullptr};
            }
          }(_node.value)) {}

    template <typename U>
    mylist(const mylist<U> &_other) : mylist(crane::node_of(_other)) {
      crane::convert_children(
          *this, _other,
          [&](mylist<A> &_to, const mylist<U> &_from, auto &_pending) {
            if (auto *_src =
                    std::get_if<typename mylist<U>::Mycons>(&_from.v())) {
              if (_src->a1) {
                std::get<Mycons>(_to.v_mut())
                    .a1 =
                    std::make_shared<mylist<A>>(crane::node_of(*_src->a1));
                _pending.add(std::get<Mycons>(_to.v_mut()).a1, _src->a1);
              }
            }
          });
    }

    static mylist<A> mynil() { return mylist<A>(Mynil{}); }

    static mylist<A> mycons(A a0, crane::shared_child_slot<mylist<A>> a1) {
      return mylist<A>(Mycons{std::move(a0), a1.take()});
    }

    static mylist<A> of(std::initializer_list<A> xs) {
      mylist<A> l = mylist<A>::mynil();
      for (auto &x : std::views::reverse(xs)) {
        l = mylist<A>::mycons(x, std::move(l));
      }
      return l;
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

  template <typename A, typename P, typename F>
  static P mylist_rect(P mynil0, F &&mycons0, const mylist<A> &m) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const mylist<A> *m;
    };

    struct _after_mylist_rect {
      A a;
      std::shared_ptr<mylist<A>> m0;
    };

    using _frame = std::variant<_call, _after_mylist_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const mylist<A> &m = *std::get<_call>(_popped).m;
        _stack.pop_back();
        if (std::holds_alternative<typename mylist<A>::Mynil>(m.v())) {
          _result = mynil0;
        } else {
          const auto &[a, m0] = std::get<typename mylist<A>::Mycons>(m.v());
          _stack.emplace_back(_after_mylist_rect{a, m0});
          _stack.emplace_back(_call{m0.get()});
        }
      } else {
        auto [a, m0] = std::move(std::get<_after_mylist_rect>(_popped));
        _stack.pop_back();
        _result = mycons0(a, *m0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename P, typename F>
  static P mylist_rec(P mynil0, F &&mycons0, const mylist<A> &m) {
    return mylist_rect<A, P>(std::move(mynil0), mycons0, m);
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
    mylist<A> cur_acc = std::move(acc);
    const mylist<A> *cur_l = &l;
    while (const auto *m =
               std::get_if<typename mylist<A>::Mycons>(&cur_l->v())) {
      const auto &[h, t] = *m;
      cur_acc = mylist<A>::mycons(h, std::move(cur_acc));
      cur_l = t.get();
    }
    return cur_acc;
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

  template <typename A, typename F>
    requires std::is_invocable_r_v<uint64_t, F &, A &>
  static uint64_t mylist_sum(F &&f, const mylist<A> &l) {
    // _stack holds the calls still to run and the work left after each.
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
        const mylist<A> &l = *std::get<_call>(_popped).l;
        _stack.pop_back();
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

  static inline const uint64_t test_rev = mylist_sum<uint64_t>(
      [](uint64_t x) { return x; },
      my_reverse<uint64_t>(mylist<uint64_t>::of({1, 2, 3})));
  static inline const uint64_t test_dual = []() -> uint64_t {
    auto [a, b] =
        dual_accum(mylist<uint64_t>::of({10, 20, 30}),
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
      mylist<uint64_t>::of({1, 2, 3, 4}));
};
