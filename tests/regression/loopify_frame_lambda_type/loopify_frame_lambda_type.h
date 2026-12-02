#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

template <typename I>
concept Monad = requires {
  typename I::template m<crane::obj>;
  {
    I::template ret<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
  {
    I::template bind<crane::obj, crane::obj>(
        std::declval<typename I::template m<crane::obj>>(),
        std::declval<crane::fn<typename I::template m<crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
};

/// Polymorphic lists and some operations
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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }
};

struct Monad0 {
  template <Monad MonadI, typename T>
  static typename MonadI::template m<T> ret(const T &x);
  template <Monad MonadI, typename T, typename U, typename F1>
  static typename MonadI::template m<U> bind(typename MonadI::template m<T> x,
                                             F1 &&x0);
};

/// `comb` recurses in the first argument of `bind`, so `Set Crane Loopify`
/// gives it a frame stack whose resume frame saves the continuation. The frame
/// declares that field's type as
/// <tt>std::decay_t\<decltype([](std::pair\<\.\.\.\> x0) { \.\.\. })\></tt> --
/// the type of a lambda *expression* written inside the struct -- and a lambda
/// expression has a type of its own: the continuation built at the push site is
/// a different closure type, so the push does not compile ("no viable
/// conversion from '(lambda at ...)'"). The body copied into the `decltype`
/// also stands the captured pattern variables in with `std::declval<T1 &>()`,
/// which trips libc++'s "std::declval can only be used in an unevaluated
/// context" static assertion, since a lambda body is evaluated.
///
/// Found in Vellvm with the global `Set Crane Loopify`:
/// `Denotation.combine_lists_varargs`, 3 of its 59 errors.
struct LoopifyFrameLambdaType {
  template <typename X> struct res {
    // TYPES
    struct Err {};

    struct Ok {
      X x;
    };

    using variant_t = std::variant<Err, Ok>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    res() {}

    explicit res(Err _v) : v_(_v) {}

    explicit res(Ok _v) : v_(std::move(_v)) {}

    template <typename CraneU>
    res(const res<CraneU> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename res<CraneU>::Err>(_other.v())) {
              return Err{};
            } else {
              const auto &[x] = std::get<typename res<CraneU>::Ok>(_other.v());
              return Ok{[&]() -> X {
                if constexpr (crane_convertible<X, const CraneU &>) {
                  return crane_convert<X>(x);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            }
          }()) {}

    static res<X> err() { return res<X>(Err{}); }

    static res<X> ok(X x) { return res<X>(Ok{std::move(x)}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct Monad_res {
    template <typename CraneA0> using m = res<CraneA0>;

    template <typename CraneA0> static res<CraneA0> ret(CraneA0 x) {
      return res<CraneA0>::ok(std::move(x));
    }

    template <typename CraneA0, typename CraneA1>
    static res<CraneA1> bind(res<CraneA0> c,
                             crane::fn<res<CraneA1>(CraneA0)> k) {
      if (std::holds_alternative<typename res<CraneA0>::Err>(c.v_mut())) {
        return res<CraneA1>::err();
      } else {
        auto &[x] = std::get<typename res<CraneA0>::Ok>(c.v_mut());
        return k(std::move(x));
      }
    }
  };

  static_assert(Monad<Monad_res>);

  template <typename A, typename B>
  static res<std::pair<List<std::pair<A, B>>, List<B>>>
  comb(const List<A> &l1, const List<B> &l2) {
    // Explicit stack for the non-tail recursion of comb.
    struct _call {
      const List<B> *l2;
      const List<A> *l1;
    };

    struct _after_comb {
      A x;
      B y;
    };

    using _frame = std::variant<_call, _after_comb>;
    res<std::pair<List<std::pair<A, B>>, List<B>>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l2, &l1});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l2_ptr, l1_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<B> &l2 = *l2_ptr;
        const List<A> &l1 = *l1_ptr;
        if (std::holds_alternative<typename List<A>::Nil>(l1.v())) {
          if (std::holds_alternative<typename List<B>::Nil>(l2.v())) {
            _result = Monad_res::template ret<
                std::pair<List<std::pair<A, B>>, List<B>>>(
                std::make_pair(List<std::pair<A, B>>::nil(), List<B>::nil()));
          } else {
            _result = Monad_res::template ret<
                std::pair<List<std::pair<A, B>>, List<B>>>(
                std::make_pair(List<std::pair<A, B>>::nil(), l2));
          }
        } else {
          const auto &[x, xs] = std::get<typename List<A>::Cons>(l1.v());
          const List<A> &xs_value = *xs;
          if (std::holds_alternative<typename List<B>::Nil>(l2.v())) {
            _result = res<std::pair<List<std::pair<A, B>>, List<B>>>::err();
          } else {
            const auto &[y, ys] = std::get<typename List<B>::Cons>(l2.v());
            const List<B> &ys_value = *ys;
            _stack.emplace_back(_after_comb{x, y});
            _stack.emplace_back(_call{ys.get(), xs.get()});
          }
        }
      } else {
        auto [x, y] = std::move(std::get<_after_comb>(_popped));
        _stack.pop_back();
        _result =
            Monad_res::template bind<std::pair<List<std::pair<A, B>>, List<B>>,
                                     std::pair<List<std::pair<A, B>>, List<B>>>(
                std::move(_result),
                [=, x = std::move(x), y = std::move(y)](
                    std::pair<List<std::pair<A, B>>, List<B>> x0) {
                  auto [l, rest] = std::move(x0);
                  return Monad_res::template ret<
                      std::pair<List<std::pair<A, B>>, List<B>>>(std::make_pair(
                      List<std::pair<A, B>>::cons(std::make_pair(x, y),
                                                  std::move(l)),
                      std::move(rest)));
                });
      }
    }
    return _result;
  }

  static bool check();
};

template <Monad MonadI, typename T>
typename MonadI::template m<T> Monad0::ret(const T &x) {
  return MonadI::template ret<T>(x);
}

template <Monad MonadI, typename T, typename U, typename F1>
typename MonadI::template m<U> Monad0::bind(typename MonadI::template m<T> x,
                                            F1 &&x0) {
  return MonadI::template bind<T, U>(std::move(x), x0);
}
