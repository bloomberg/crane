#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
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

struct FixSharedPtrField {
  /// A value-type inductive with recursive self-reference (shared_ptr). Pattern
  /// matching creates structured bindings to fields including the shared_ptr
  /// tail. A local fixpoint captures these bindings by `&`, then escapes
  /// through `option`.
  ///
  /// BUG: The structured bindings `h` and `t` from the match are references
  /// into the variant's data. The shared_ptr `t` is a reference to the
  /// shared_ptr field of the variant. When the fixpoint escapes, the references
  /// dangle. The shared_ptr `t` may be destroyed, freeing the tail list.
  /// Calling the closure then dereferences freed heap memory.
  ///
  /// This differs from closure_map_escape: the captured shared_ptr `t` is used
  /// to traverse heap-allocated data (mylist_sum t), not just read a POD value.
  /// Freeing the shared_ptr causes a use-after-free on HEAP memory (not just
  /// stack).
  struct mylist {
    // TYPES
    struct Mynil {};

    struct Mycons {
      uint64_t a0;
      std::shared_ptr<mylist> a1;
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

    static mylist mynil() { return mylist(Mynil{}); }

    static mylist mycons(uint64_t a0, crane::shared_child_slot<mylist> a1) {
      return mylist(Mycons{a0, a1.take()});
    }

    static mylist of(std::initializer_list<uint64_t> xs) {
      mylist l = mylist::mynil();
      for (auto &x : std::views::reverse(xs)) {
        l = mylist::mycons(x, std::move(l));
      }
      return l;
    }

    // MANIPULATORS
    ~mylist() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<mylist> {
        if (auto *_alt = std::get_if<Mycons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<mylist> _cur = _next(v_mut());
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

    /// Local fixpoint captures `h : nat` (POD) and `t : shared_ptr<mylist>`
    /// from the match on value-type `FixSharedPtrField::mylist`. Both are
    /// captured by `&`.
    std::optional<crane::fn<uint64_t(uint64_t)>> make_list_fn() const {
      if (std::holds_alternative<Mynil>(this->v())) {
        return std::optional<crane::fn<uint64_t(uint64_t)>>();
      }
      const auto &[h, t] = std::get<Mycons>(this->v());
      const mylist &t_value = *t;
      auto compute = [=, t_value = t_value](uint64_t x) -> uint64_t {
        // _stack holds the calls still to run and the work left after each.
        struct _call {
          uint64_t x;
        };

        struct _after_compute {};

        using _frame = std::variant<_call, _after_compute>;
        uint64_t _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{x});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            auto [x] = std::move(std::get<_call>(_popped));
            _stack.pop_back();
            if (x == 0) {
              _result = h + t_value.mylist_sum();
            } else {
              uint64_t x_ = x - 1;
              _stack.emplace_back(_after_compute{});
              _stack.emplace_back(_call{x_});
            }
          } else {
            _stack.pop_back();
            ++_result;
          }
        }
        return _result;
      };
      return std::make_optional<crane::fn<uint64_t(uint64_t)>>(
          std::move(compute));
    }

    uint64_t mylist_length() const {
      std::size_t _pending = 0;
      const mylist *cur = this;
      while (const auto *m = std::get_if<Mycons>(&cur->v())) {
        const auto &[_, t] = *m;
        ++_pending;
        cur = t.get();
      }
      return _pending;
    }

    uint64_t mylist_sum() const {
      const mylist *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const mylist *_self;
      };

      struct _after_mylist_sum {
        uint64_t h;
      };

      using _frame = std::variant<_call, _after_mylist_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Mynil>(_self->v())) {
            _result = 0;
          } else {
            const auto &[h, t] = std::get<Mycons>(_self->v());
            _stack.emplace_back(_after_mylist_sum{h});
            _stack.emplace_back(_call{t.get()});
          }
        } else {
          auto [h] = std::move(std::get<_after_mylist_sum>(_popped));
          _stack.pop_back();
          _result = h + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F>
    P mylist_rec(P mynil0, F &&mycons0) const {
      return this->template mylist_rect<P>(std::move(mynil0), mycons0);
    }

    template <typename P, typename F>
    P mylist_rect(P mynil0, F &&mycons0) const {
      const mylist *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const mylist *_self;
      };

      struct _after_mylist_rect {
        uint64_t n;
        std::shared_ptr<mylist> m0;
      };

      using _frame = std::variant<_call, _after_mylist_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Mynil>(_self->v())) {
            _result = mynil0;
          } else {
            const auto &[n, m0] = std::get<Mycons>(_self->v());
            _stack.emplace_back(_after_mylist_rect{n, m0});
            _stack.emplace_back(_call{m0.get()});
          }
        } else {
          auto [n, m0] = std::move(std::get<_after_mylist_rect>(_popped));
          _stack.pop_back();
          _result = mycons0(n, *m0, std::move(_result));
        }
      }
      return _result;
    }
  };

  /// A second inductive to prevent methodification of make_list_fn.
  struct wrapper {
    // DATA
    mylist a0;

    // ACCESSORS
    wrapper clone() const { return {a0}; }

    // CREATORS
    static wrapper wrap(mylist a0) { return {std::move(a0)}; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const mylist &>
  static P wrapper_rect(F &&wrap, const wrapper &w) {
    const auto &[m] = w;
    return wrap(m);
  }

  template <typename P, typename F>
  static P wrapper_rec(F &&wrap, const wrapper &w) {
    return wrapper_rect<P>(wrap, w);
  }

  /// test1: l = `10, 20, 30`, h=10, t=`20,30`, mylist_sum(t)=50. compute(5) =
  /// (10+50) + 5 = 65. Bug: h and t captured by `&`, dangle after match scope
  /// ends.
  static inline const uint64_t test1 = []() -> uint64_t {
    auto _cs = mylist::of({10, 20, 30}).make_list_fn();
    if (_cs.has_value()) {
      const crane::fn<uint64_t(uint64_t)> &f = *_cs;
      return f(UINT64_C(5));
    } else {
      return 999;
    }
  }();
  /// test2: With intervening allocation to increase stack pressure. l =
  /// `100, 200`, h=100, t=`200`, mylist_sum(t)=200. compute(0) = 100+200 = 300.
  static inline const uint64_t test2 = []() {
    std::optional<crane::fn<uint64_t(uint64_t)>> opt =
        mylist::mycons(100,
                       mylist::mycons(200, mylist::mynil()))
            .make_list_fn();
    uint64_t noise = mylist::of({1, 2, 3}).mylist_sum();
    if (opt.has_value()) {
      const crane::fn<uint64_t(uint64_t)> &f = *opt;
      return f(UINT64_C(0));
    } else {
      return noise;
    }
  }();
  /// test3: Longer list, use mylist_length on captured tail. l =
  /// `5, 10, 15, 20, 25`, h=5, t=`10,15,20,25`, mylist_sum(t) = 70, compute(10)
  /// = (5+70)+10 = 85.
  static inline const uint64_t test3 = []() -> uint64_t {
    auto _cs = mylist::of({5, 10, 15, 20, 25}).make_list_fn();
    if (_cs.has_value()) {
      const crane::fn<uint64_t(uint64_t)> &f = *_cs;
      return f(UINT64_C(10));
    } else {
      return 999;
    }
  }();
  /// Dummy use of wrapper to keep it alive for extraction.
  static wrapper wrap_list(const mylist &l);
};
