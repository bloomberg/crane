#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

/// Use-after-move: a constructor field is moved out of an owned scrutinee while
/// a sibling argument of the same call still reads that scrutinee.
///
/// Ingredients, all of which are needed:
///
/// - `mylist` is polymorphic, so `grab` stays a free function instead of being
/// methodified onto a `const this` (a `const` receiver silently degrades
/// `std::move` to a copy and hides the problem).
/// - `o` escapes through the `mynil` branch, so escape analysis marks it {i
/// owned} and it is passed by value. Owned scrutinees are destructured with
/// `auto& [a0, a1] = std::get<Mycons>(o.v_mut())`, i.e. `a0` is a mutable
/// reference {i into} `o`.
/// - the element type `inner` is a non-trivial inductive, so moving `a0` really
/// does hollow out `o`'s head (a trivial `nat` element would make the move a
/// no-op).
/// - `h` occurs exactly once in the branch, so move-on-last-use fires and emits
/// `std::move(a0)`.
///
/// Crane used to emit
///
/// {`auto& [a0, a1] = std::get<Mycons>(o.v_mut()); return pack::pack0(std::move(a0), osum(o));`}
///
/// The two arguments are {i unsequenced}: `std::move(a0)` consumes `o`'s head
/// element, and `osum(o)` walks the very same `o`. Whichever order the compiler
/// picks, one of them is wrong; with clang the move happened first, so `osum`
/// read a moved-from `inner` whose tail `shared_ptr` was null and dereferenced
/// it.
///
/// `gen_match_branch` now suppresses field moves whenever the branch body still
/// reads the owned scrutinee, so the field is copied instead and `run 1 = 6`.
struct CtorArgMoveAlias {
  struct inner {
    // TYPES
    struct INil {};

    struct ICons {
      uint64_t a0;
      std::shared_ptr<inner> a1;
    };

    using variant_t = std::variant<INil, ICons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    inner() {}

    explicit inner(INil _v) : v_(_v) {}

    explicit inner(ICons _v) : v_(std::move(_v)) {}

    static inner inil() { return inner(INil{}); }

    static inner icons(uint64_t a0, crane::shared_child_slot<inner> a1) {
      return inner(ICons{a0, a1.take()});
    }

    // MANIPULATORS
    ~inner() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<inner> {
        if (auto *_alt = std::get_if<ICons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<inner> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    inner(const inner &) = default;
    inner &operator=(const inner &) = default;
    inner(inner &&) = default;
    inner &operator=(inner &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t isum() const {
      const inner *_self = this;

      // Explicit stack for the non-tail recursion of isum.
      struct _call {
        const inner *_self;
      };

      struct _after_isum {
        uint64_t x;
      };

      using _frame = std::variant<_call, _after_isum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<inner::INil>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[x, xs] = std::get<inner::ICons>(_sv.v());
            _stack.emplace_back(_after_isum{x});
            _stack.emplace_back(_call{xs.get()});
          }
        } else {
          auto [x] = std::move(std::get<_after_isum>(_popped));
          _stack.pop_back();
          _result = x + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F1> P inner_rec(P f, F1 &&f0) const {
      return this->template inner_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P inner_rect(P f, F1 &&f0) const {
      const inner *_self = this;

      // Explicit stack for the non-tail recursion of inner_rect.
      struct _call {
        const inner *_self;
      };

      struct _after_inner_rect {
        uint64_t n;
        std::shared_ptr<inner> i0;
      };

      using _frame = std::variant<_call, _after_inner_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<inner::INil>(_sv.v())) {
            _result = f;
          } else {
            const auto &[n, i0] = std::get<inner::ICons>(_sv.v());
            _stack.emplace_back(_after_inner_rect{n, i0});
            _stack.emplace_back(_call{i0.get()});
          }
        } else {
          auto [n, i0] = std::move(std::get<_after_inner_rect>(_popped));
          _stack.pop_back();
          _result = f0(n, *i0, std::move(_result));
        }
      }
      return _result;
    }
  };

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

    template <typename T1, typename F1> T1 mylist_rec(T1 f, F1 &&f0) const {
      return this->template mylist_rect<T1>(std::move(f), f0);
    }

    template <typename T1, typename F1> T1 mylist_rect(T1 f, F1 &&f0) const {
      const mylist<A> *_self = this;

      // Explicit stack for the non-tail recursion of mylist_rect.
      struct _call {
        const mylist<A> *_self;
      };

      struct _after_mylist_rect {
        A y;
        std::shared_ptr<mylist<A>> m0;
      };

      using _frame = std::variant<_call, _after_mylist_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<typename mylist<A>::Mynil>(_sv.v())) {
            _result = f;
          } else {
            const auto &[y, m0] = std::get<typename mylist<A>::Mycons>(_sv.v());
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
  };

  struct pack {
    // TYPES
    struct Pack0 {
      inner a0;
      uint64_t a1;
    };

    struct PList {
      mylist<inner> a0;
    };

    using variant_t = std::variant<Pack0, PList>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    pack() {}

    explicit pack(Pack0 _v) : v_(std::move(_v)) {}

    explicit pack(PList _v) : v_(std::move(_v)) {}

    static pack pack0(inner a0, uint64_t a1) {
      return pack(Pack0{std::move(a0), a1});
    }

    static pack plist(mylist<inner> a0) { return pack(PList{std::move(a0)}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F0, typename F1>
    requires std::is_invocable_r_v<P, F0 &, const inner &, const uint64_t &> &&
             std::is_invocable_r_v<P, F1 &, const mylist<inner> &>
  static P pack_rect(F0 &&f, F1 &&f0, const pack &p) {
    if (std::holds_alternative<pack::Pack0>(p.v())) {
      const auto &[i, n] = std::get<pack::Pack0>(p.v());
      return f(i, n);
    } else {
      const auto &[m] = std::get<pack::PList>(p.v());
      return f0(m);
    }
  }

  template <typename P, typename F0, typename F1>
  static P pack_rec(F0 &&f, F1 &&f0, const pack &p) {
    return pack_rect<P>(f, f0, p);
  }

  static uint64_t osum(const mylist<inner> &o);
  /// `h` is the sole occurrence of the head field, so Crane moves it out of
  /// @p o; the sibling argument `osum o` still reads the whole @p o.
  static pack grab(const mylist<inner> &o);
  /// `o = [ICons n (ICons (S n) INil)]`, so `osum o = 2n+1` and
  /// `isum h = 2n+1`; the result is `4n+2`, i.e. `6` for `n = 1`.
  static uint64_t run(uint64_t n);
};
