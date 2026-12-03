#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct DeepDestruct {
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

  /// Tail-recursive list builder — should compile to a loop.
  static mylist<uint64_t> build_aux(uint64_t n, mylist<uint64_t> acc);
  static mylist<uint64_t> build(uint64_t n);
  /// Simple accessor to observe the result.
  static uint64_t head_or_zero(const mylist<uint64_t> &l);
};
