#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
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
};

struct FunctionVernac {
  template <typename F> static uint64_t div2_F(F &&div3, uint64_t n) {
    if (n == 0) {
      return 0;
    }
    uint64_t n0 = n - 1;
    if (n0 == 0) {
      return 0;
    }
    uint64_t p = n0 - 1;
    return div3(p) + 1;
  }

  static uint64_t div2_terminate(uint64_t n);
  static uint64_t div2(uint64_t n);

  struct R_div2 {
    // TYPES
    struct R_div2_0 {
      uint64_t n;
    };

    struct R_div2_1 {
      uint64_t n;
    };

    struct R_div2_2 {
      uint64_t n;
      uint64_t p;
      uint64_t a2;
      std::shared_ptr<R_div2> _res;
    };

    using variant_t = std::variant<R_div2_0, R_div2_1, R_div2_2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    R_div2() {}

    explicit R_div2(R_div2_0 _v) : v_(std::move(_v)) {}

    explicit R_div2(R_div2_1 _v) : v_(std::move(_v)) {}

    explicit R_div2(R_div2_2 _v) : v_(std::move(_v)) {}

    static R_div2 r_div2_0(uint64_t n) { return R_div2(R_div2_0{n}); }

    static R_div2 r_div2_1(uint64_t n) { return R_div2(R_div2_1{n}); }

    static R_div2 r_div2_2(uint64_t n, uint64_t p, uint64_t a2,
                           crane::shared_child_slot<R_div2> _res) {
      return R_div2(R_div2_2{n, p, a2, _res.take()});
    }

    // MANIPULATORS
    ~R_div2() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<R_div2> {
        if (auto *_alt = std::get_if<R_div2_2>(&_v)) {
          if (_alt->_res && _alt->_res.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->_res);
          }
        }
        return nullptr;
      };
      std::shared_ptr<R_div2> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    R_div2(const R_div2 &) = default;
    R_div2 &operator=(const R_div2 &) = default;
    R_div2(R_div2 &&) = default;
    R_div2 &operator=(R_div2 &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F, typename G, typename H>
    P R_div2_rec(F &&r_div2_0, G &&r_div2_1, H &&r_div2_2, uint64_t _x,
                 uint64_t _x0) const {
      return this->template R_div2_rect<P>(r_div2_0, r_div2_1, r_div2_2, _x,
                                           _x0);
    }

    template <typename P, typename F, typename G, typename H>
      requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &>
    P R_div2_rect(F &&r_div2_0, G &&r_div2_1, H &&r_div2_2, uint64_t _x,
                  uint64_t _x0) const {
      const R_div2 *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const R_div2 *_self;
        uint64_t _x;
        uint64_t _x0;
      };

      struct _after_R_div2_rect {
        uint64_t n1;
        uint64_t p;
        uint64_t res_;
        std::shared_ptr<R_div2> r0;
      };

      using _frame = std::variant<_call, _after_R_div2_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, _x, _x0});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, _x, _x0] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<R_div2_0>(_self->v())) {
            const auto &[n1] = std::get<R_div2_0>(_self->v());
            _result = r_div2_0(n1);
          } else if (std::holds_alternative<R_div2_1>(_self->v())) {
            const auto &[n1] = std::get<R_div2_1>(_self->v());
            _result = r_div2_1(n1);
          } else {
            const auto &[n1, p, res_, r0] = std::get<R_div2_2>(_self->v());
            _stack.emplace_back(_after_R_div2_rect{n1, p, res_, r0});
            _stack.emplace_back(_call{r0.get(), p, res_});
          }
        } else {
          auto [n1, p, res_, r0] =
              std::move(std::get<_after_R_div2_rect>(_popped));
          _stack.pop_back();
          _result = r_div2_2(n1, p, res_, *r0, std::move(_result));
        }
      }
      return _result;
    }
  };

  template <typename P, typename F, typename G, typename H>
  static P div2_rect(F &&r_div2_0, G &&r_div2_1, H &&r_div2_2, uint64_t n) {
    crane::fn<P(uint64_t, P)> r_div2_3 =
        [=](uint64_t _pa0, P _pa1) { return r_div2_2(n, _pa0, _pa1); };
    P r_div2_4 = r_div2_1(n);
    P r_div2_5 = r_div2_0(n);
    if (n == 0) {
      return r_div2_5;
    }
    uint64_t n0 = n - 1;
    if (n0 == 0) {
      return r_div2_4;
    }
    uint64_t n1 = n0 - 1;
    crane::fn<P(P)> r_div2_6 = [=, r_div2_3 = std::move(r_div2_3)](P _pa0) {
      return r_div2_3(n1, _pa0);
    };
    return r_div2_6(div2_rect<P>(r_div2_0, r_div2_1, r_div2_2, n1));
  }

  template <typename P, typename F, typename G, typename H>
  static P div2_rec(F &&r_div2_0, G &&r_div2_1, H &&r_div2_2, uint64_t n) {
    return div2_rect<P>(r_div2_0, r_div2_1, r_div2_2, n);
  }

  static R_div2 R_div2_correct(uint64_t n, uint64_t res_);

  template <typename F>
  static uint64_t list_sum_F(F &&list_sum0, const List<uint64_t> &l) {
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      return 0;
    }
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
    return x + list_sum0(*xs);
  }

  static uint64_t list_sum_terminate(const List<uint64_t> &l);
  static uint64_t list_sum(const List<uint64_t> &l);

  struct R_list_sum {
    // TYPES
    struct R_list_sum_0 {
      List<uint64_t> l;
    };

    struct R_list_sum_1 {
      List<uint64_t> l;
      uint64_t x;
      List<uint64_t> xs;
      uint64_t a3;
      std::shared_ptr<R_list_sum> _res;
    };

    using variant_t = std::variant<R_list_sum_0, R_list_sum_1>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    R_list_sum() {}

    explicit R_list_sum(R_list_sum_0 _v) : v_(std::move(_v)) {}

    explicit R_list_sum(R_list_sum_1 _v) : v_(std::move(_v)) {}

    static R_list_sum r_list_sum_0(List<uint64_t> l) {
      return R_list_sum(R_list_sum_0{std::move(l)});
    }

    static R_list_sum r_list_sum_1(List<uint64_t> l, uint64_t x,
                                   List<uint64_t> xs, uint64_t a3,
                                   crane::shared_child_slot<R_list_sum> _res) {
      return R_list_sum(
          R_list_sum_1{std::move(l), x, std::move(xs), a3, _res.take()});
    }

    // MANIPULATORS
    ~R_list_sum() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<R_list_sum> {
        if (auto *_alt = std::get_if<R_list_sum_1>(&_v)) {
          if (_alt->_res && _alt->_res.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->_res);
          }
        }
        return nullptr;
      };
      std::shared_ptr<R_list_sum> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    R_list_sum(const R_list_sum &) = default;
    R_list_sum &operator=(const R_list_sum &) = default;
    R_list_sum(R_list_sum &&) = default;
    R_list_sum &operator=(R_list_sum &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F, typename G>
    P R_list_sum_rec(F &&r_list_sum_0, G &&r_list_sum_1,
                     const List<uint64_t> &_x, uint64_t _x0) const {
      return this->template R_list_sum_rect<P>(r_list_sum_0, r_list_sum_1, _x,
                                               _x0);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const List<uint64_t> &>
    P R_list_sum_rect(F &&r_list_sum_0, G &&r_list_sum_1,
                      const List<uint64_t> &_x, uint64_t _x0) const {
      const R_list_sum *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const R_list_sum *_self;
        const List<uint64_t> *_x;
        uint64_t _x0;
      };

      struct _after_R_list_sum_rect {
        List<uint64_t> l0;
        uint64_t x;
        List<uint64_t> xs;
        uint64_t res_;
        std::shared_ptr<R_list_sum> r0;
      };

      using _frame = std::variant<_call, _after_R_list_sum_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, &_x, _x0});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          const List<uint64_t> &_x = *std::get<_call>(_popped)._x;
          auto [_self, _, _x0] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<R_list_sum_0>(_self->v())) {
            const auto &[l0] = std::get<R_list_sum_0>(_self->v());
            _result = r_list_sum_0(l0);
          } else {
            const auto &[l0, x, xs, res_, r0] =
                std::get<R_list_sum_1>(_self->v());
            _stack.emplace_back(_after_R_list_sum_rect{l0, x, xs, res_, r0});
            _stack.emplace_back(_call{r0.get(), &xs, res_});
          }
        } else {
          auto [l0, x, xs, res_, r0] =
              std::move(std::get<_after_R_list_sum_rect>(_popped));
          _stack.pop_back();
          _result = r_list_sum_1(l0, x, xs, res_, *r0, std::move(_result));
        }
      }
      return _result;
    }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const List<uint64_t> &> &&
             std::is_invocable_r_v<P, const G &, const List<uint64_t> &,
                                   uint64_t &, List<uint64_t> &, P &>
  static P list_sum_rect(F &&r_list_sum_0, G &&r_list_sum_1,
                         const List<uint64_t> &l) {
    crane::fn<P(uint64_t, List<uint64_t>, P)> r_list_sum_2 =
        [=, l = l](uint64_t _pa0, List<uint64_t> _pa1, P _pa2) {
          return r_list_sum_1(l, _pa0, _pa1, _pa2);
        };
    P r_list_sum_3 = r_list_sum_0(l);
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      return r_list_sum_3;
    }
    const auto &[n, l0] = std::get<List<uint64_t>::Cons>(l.v());
    const List<uint64_t> &l0_value = *l0;
    crane::fn<P(P)> r_list_sum_4 = [=, l0_value = l0_value,
                                    r_list_sum_2 = std::move(r_list_sum_2)](
        P _pa0) { return r_list_sum_2(n, l0_value, _pa0); };
    return r_list_sum_4(list_sum_rect<P>(r_list_sum_0, r_list_sum_1, l0_value));
  }

  template <typename P, typename F, typename G>
  static P list_sum_rec(F &&r_list_sum_0, G &&r_list_sum_1,
                        const List<uint64_t> &l) {
    return list_sum_rect<P>(r_list_sum_0, r_list_sum_1, l);
  }

  static R_list_sum R_list_sum_correct(const List<uint64_t> &l, uint64_t res_);
  static inline const uint64_t test_div2 = div2(10);
  static inline const uint64_t test_sum =
      list_sum(List<uint64_t>::of({1, 2, 3, 4, 5}));
};
