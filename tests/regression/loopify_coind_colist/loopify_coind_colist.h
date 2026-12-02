#pragma once
/// @file

#include "crane_fn.h"
#include "lazy.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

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
};

struct LoopifyCoindColist {
  template <typename A> struct colist {
    // TYPES
    struct Conil {};

    template <typename CraneS0 = colist<A>> struct Cocons_ {
      A a0;
      CraneS0 a1;
    };

    using Cocons = Cocons_<>;
    using variant_t = std::variant<Conil, Cocons>;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    colist() {}

    explicit colist(Conil _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit colist(Cocons _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit colist(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static colist<A> conil() {
      return colist<A>(
          crane::lazy<variant_t>(std::in_place, std::in_place_index<0>));
    }

    static colist<A> cocons(A a0, colist<A> a1) {
      return colist<A>(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<1>, std::move(a0), std::move(a1)));
    }

    explicit colist(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

    template <typename F> static colist<A> lazy_(F &&thunk) {
      return colist<A>(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  template <typename A, typename B>
  static colist<B> comap(const std::type_identity_t<crane::fn<B(A)>> &f,
                         const colist<A> &l) {
    if (std::holds_alternative<typename colist<A>::Conil>(l.v())) {
      return colist<B>::conil();
    } else {
      const auto &[x, xs] = std::get<typename colist<A>::Cocons>(l.v());
      return colist<B>::lazy_(
          [=, f = f, x = x]() mutable -> typename colist<B>::Cocons {
            return {f(x), comap<A, B>(f, xs)};
          });
    }
  }

  template <typename A>
  static colist<A> cotake(uint64_t n, const colist<A> &l) {
    if (n == 0) {
      return colist<A>::conil();
    }
    uint64_t n_ = n - 1;
    if (std::holds_alternative<typename colist<A>::Conil>(l.v())) {
      return colist<A>::conil();
    } else {
      const auto &[x, xs] = std::get<typename colist<A>::Cocons>(l.v());
      return colist<A>::lazy_(
          [=, x = x]() mutable -> typename colist<A>::Cocons {
            return {x, cotake<A>(n_, xs)};
          });
    }
  }

  template <typename A> static colist<A> from_list(const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return colist<A>::conil();
    } else {
      const auto &[x, xs] = std::get<typename List<A>::Cons>(l.v());
      const List<A> &xs_value = *xs;
      return colist<A>::lazy_(
          [=, x = x, xs_value = xs_value]() mutable -> typename colist<A>::Cocons {
            return {x, from_list<A>(xs_value)};
          });
    }
  }

  template <typename A>
  static List<A> to_list(uint64_t fuel, const colist<A> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    colist<A> cur_l = l;
    while (true) {
      if (fuel == 0) {
        auto _value = List<A>::nil();
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      uint64_t f = fuel - 1;
      if (std::holds_alternative<typename colist<A>::Conil>(cur_l.v())) {
        auto _value = List<A>::nil();
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename colist<A>::Cocons>(cur_l.v());
        auto _cell = typename List<A>::Cons(x, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur_l = xs;
        fuel = f;
        continue;
      }
    }
    return std::move(*_root);
  }

  static inline const List<uint64_t> test_comap = to_list<uint64_t>(
      5,
      comap<uint64_t, uint64_t>(
          [](uint64_t n) { return n * 2; },
          from_list<uint64_t>(List<uint64_t>::cons(
              UINT64_C(1),
              List<uint64_t>::cons(
                  UINT64_C(2),
                  List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil()))))));
  static inline const List<uint64_t> test_cotake = to_list<uint64_t>(
      10,
      cotake<uint64_t>(2,
                       from_list<uint64_t>(List<uint64_t>::cons(
                           UINT64_C(10),
                           List<uint64_t>::cons(
                               UINT64_C(20),
                               List<uint64_t>::cons(UINT64_C(30),
                                                    List<uint64_t>::nil()))))));
};
