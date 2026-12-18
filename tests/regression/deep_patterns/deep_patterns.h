#pragma once
/// @file

#include "crane_fn.h"
#include "saturating.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <numeric>
#include <optional>
#include <ranges>
#include <stdexcept>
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

  template <typename U>
    requires crane_convertible<A, const U &>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
          }
        }()) {}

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

struct DeepPatterns {
  static uint64_t
  deep_option(std::optional<std::optional<std::optional<uint64_t>>> x);
  static uint64_t deep_pair(
      std::pair<std::pair<uint64_t, uint64_t>,
                std::pair<uint64_t, uint64_t>> p);
  static uint64_t list_shape(const List<uint64_t> &l);
  struct outer;
  struct inner;

  struct outer {
    // TYPES
    struct OLeft {
      std::shared_ptr<inner> a0;
    };

    struct ORight {
      uint64_t a0;
    };

    using variant_t = std::variant<OLeft, ORight>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    outer() {}

    explicit outer(OLeft _v) : v_(std::move(_v)) {}

    explicit outer(ORight _v) : v_(std::move(_v)) {}

    static outer oleft(inner a0) {
      return outer(OLeft{std::make_shared<inner>(std::move(a0))});
    }

    static outer oright(uint64_t a0) { return outer(ORight{a0}); }

    // MANIPULATORS
    ~outer() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<OLeft>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<outer>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<inner>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
            }
          }
        }
      }
    }

    outer(const outer &) = default;
    outer &operator=(const outer &) = default;
    outer(outer &&) = default;
    outer &operator=(outer &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct inner {
    // TYPES
    struct ILeft {
      uint64_t a0;
    };

    struct IRight {
      bool a0;
    };

    using variant_t = std::variant<ILeft, IRight>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    inner() {}

    explicit inner(ILeft _v) : v_(std::move(_v)) {}

    explicit inner(IRight _v) : v_(std::move(_v)) {}

    static inner ileft(uint64_t a0) { return inner(ILeft{a0}); }

    static inner iright(bool a0) { return inner(IRight{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, G &, const uint64_t &>
  static P outer_rect(F &&oLeft, G &&oRight, const outer &o) {
    if (std::holds_alternative<outer::OLeft>(o.v())) {
      const auto &[i] = std::get<outer::OLeft>(o.v());
      return oLeft(*i);
    } else {
      const auto &[n] = std::get<outer::ORight>(o.v());
      return oRight(n);
    }
  }

  template <typename P, typename F, typename G>
  static P outer_rec(F &&oLeft, G &&oRight, const outer &o) {
    return outer_rect<P>(oLeft, oRight, o);
  }

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const bool &>
  static P inner_rect(F &&iLeft, G &&iRight, const inner &i) {
    if (std::holds_alternative<inner::ILeft>(i.v())) {
      const auto &[n] = std::get<inner::ILeft>(i.v());
      return iLeft(n);
    } else {
      const auto &[b] = std::get<inner::IRight>(i.v());
      return iRight(b);
    }
  }

  template <typename P, typename F, typename G>
  static P inner_rec(F &&iLeft, G &&iRight, const inner &i) {
    return inner_rect<P>(iLeft, iRight, i);
  }

  static uint64_t deep_sum(const outer &o);
  static uint64_t
  complex_match(const std::optional<std::pair<uint64_t, List<uint64_t>>> &x);
  static uint64_t guarded_match(std::pair<uint64_t, uint64_t> p);

  template <typename A, typename B> struct pair {
    // DATA
    A a0;
    B a1;

    // ACCESSORS
    pair<A, B> clone() const { return {a0, a1}; }

    template <typename U0, typename U1>
      requires crane_convertible<U0, const A &> &&
               crane_convertible<U1, const B &>
    operator pair<U0, U1>() const {
      return {[&]() -> U0 {
                if constexpr (crane_convertible<U0, const A &>) {
                  return crane_convert<U0>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }(),
              [&]() -> U1 {
                if constexpr (crane_convertible<U1, const B &>) {
                  return crane_convert<U1>(a1);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
    }

    // CREATORS
    static pair<A, B> pair0(A a0, B a1) {
      return {std::move(a0), std::move(a1)};
    }

    template <typename T1, typename F> T1 pair_rec(F &&pair0) const {
      return this->template pair_rect<T1>(pair0);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &, const B &>
    T1 pair_rect(F &&pair0) const {
      const auto &[a, b] = *this;
      return pair0(a, b);
    }
  };

  template <typename A> struct mylist {
    // TYPES
    struct Nil {};

    struct Cons {
      A a0;
      std::shared_ptr<mylist<A>> a1;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mylist() {}

    explicit mylist(Nil _v) : v_(_v) {}

    explicit mylist(Cons _v) : v_(std::move(_v)) {}

    template <typename U>
      requires crane_convertible<A, const U &>
    mylist(const mylist<U> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename mylist<U>::Nil>(_other.v())) {
              return Nil{};
            } else {
              const auto &[a0, a1] =
                  std::get<typename mylist<U>::Cons>(_other.v());
              return Cons{
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const U &>) {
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

    static mylist<A> nil() { return mylist<A>(Nil{}); }

    static mylist<A> cons(A a0, crane::shared_child_slot<mylist<A>> a1) {
      return mylist<A>(Cons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~mylist() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<mylist<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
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

    template <typename T1, typename F> T1 mylist_rec(T1 nil0, F &&cons0) const {
      return this->template mylist_rect<T1>(std::move(nil0), cons0);
    }

    template <typename T1, typename F>
    T1 mylist_rect(T1 nil0, F &&cons0) const {
      const mylist<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const mylist<A> *_self;
      };

      struct _after_mylist_rect {
        A a;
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
          if (std::holds_alternative<Nil>(_self->v())) {
            _result = nil0;
          } else {
            const auto &[a, m0] = std::get<Cons>(_self->v());
            _stack.emplace_back(_after_mylist_rect{a, m0});
            _stack.emplace_back(_call{m0.get()});
          }
        } else {
          auto [a, m0] = std::move(std::get<_after_mylist_rect>(_popped));
          _stack.pop_back();
          _result = cons0(a, *m0, std::move(_result));
        }
      }
      return _result;
    }
  };

  static uint64_t match_pair_list(const mylist<pair<uint64_t, uint64_t>> &l);
  static uint64_t match_two(const mylist<uint64_t> &l);
  static uint64_t match_triple(const mylist<mylist<mylist<uint64_t>>> &l);
  static uint64_t deep_wildcard(
      const pair<pair<uint64_t, uint64_t>, pair<uint64_t, uint64_t>> &p);
  static inline const uint64_t test_deep_some =
      deep_option(std::make_optional<std::optional<std::optional<uint64_t>>>(
          std::make_optional<std::optional<uint64_t>>(
              std::make_optional<uint64_t>(UINT64_C(42)))));
  static inline const uint64_t test_deep_none =
      deep_option(
          std::make_optional<std::optional<std::optional<uint64_t>>>(
              std::make_optional<std::optional<uint64_t>>(
                  std::optional<uint64_t>())));
  static inline const uint64_t test_deep_pair =
      deep_pair(std::make_pair(std::make_pair(UINT64_C(1), UINT64_C(2)),
                               std::make_pair(UINT64_C(3), UINT64_C(4))));
  static inline const uint64_t test_shape_3 =
      list_shape(List<uint64_t>::of({10, 20, 30}));
  static inline const uint64_t test_shape_long =
      list_shape(List<uint64_t>::of({1, 2, 3, 4, 5, 6}));
  static inline const uint64_t test_deep_sum =
      deep_sum(outer::oleft(inner::ileft(77)));
  static inline const uint64_t test_complex =
      complex_match(std::make_optional<std::pair<uint64_t, List<uint64_t>>>(
          std::make_pair(UINT64_C(5), List<uint64_t>::of({10, 20, 30}))));
  static inline const uint64_t test_guarded =
      guarded_match(std::make_pair(UINT64_C(3), UINT64_C(7)));
  static inline const uint64_t test_pair_list =
      match_pair_list(mylist<pair<uint64_t, uint64_t>>::cons(
          pair<uint64_t, uint64_t>::pair0(5, 3),
          mylist<pair<uint64_t, uint64_t>>::nil()));
  static inline const uint64_t test_two_one =
      match_two(mylist<uint64_t>::cons(7, mylist<uint64_t>::nil()));
  static inline const uint64_t test_two_many = match_two(mylist<uint64_t>::cons(
      7, mylist<uint64_t>::cons(8, mylist<uint64_t>::nil())));
  static inline const uint64_t test_triple =
      match_triple(mylist<mylist<mylist<uint64_t>>>::cons(
          mylist<mylist<uint64_t>>::cons(
              mylist<uint64_t>::cons(9, mylist<uint64_t>::nil()),
              mylist<mylist<uint64_t>>::nil()),
          mylist<mylist<mylist<uint64_t>>>::nil()));
  static inline const uint64_t test_wildcard = deep_wildcard(
      pair<pair<uint64_t, uint64_t>, pair<uint64_t, uint64_t>>::pair0(
          pair<uint64_t, uint64_t>::pair0(1, 2),
          pair<uint64_t, uint64_t>::pair0(3, 4)));
  static inline const uint64_t t =
      test_deep_some + test_deep_none + test_deep_pair + test_shape_3 +
      test_shape_long + test_deep_sum + test_complex + test_guarded +
      test_pair_list + test_two_one + test_two_many + test_triple +
      test_wildcard;
};
