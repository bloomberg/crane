#pragma once
/// @file
/// A polymorphic constant with an implicit type argument stored in a record
/// field of quantified type, `mkNt (@nt6)`, read back and applied at `nat` and
/// `list nat`. Expected: 6. The projection `run_nt` inside the generic lambda
/// took its carrier `G` from the expected result, `std::optional<X>`, instead
/// of at the erased element, `std::optional<crane::obj>`: converting the stored
/// `crane::fn<crane::obj(crane::obj)>` to that record then cast the boxed
/// `std::optional<crane::obj>` to `std::optional<X>` and threw
/// std::bad_any_cast. Found by Ephyra round 32 (FZ_RANK2).

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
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
  explicit List(crane::source_node<List<U>> _node)
      : v_([&](const List<U> &_other) -> variant_t {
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
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  List(const List<U> &_other) : List(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](List<A> &_to, const List<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename List<U>::Cons>(&_from.v())) {
            if (_src->l) {
              std::get<Cons>(_to.v_mut())
                  .l = std::make_shared<List<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Cons>(_to.v_mut()).l, _src->l);
            }
          }
        });
  }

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

struct RecordRank2FieldAnyCast {
  template <typename F, typename G> struct ntbox {
    crane::fn<G(F)> run_nt;

    // ACCESSORS
    template <typename U0, typename U1> operator ntbox<U0, U1>() const {
      return {crane_convert<crane::fn<U1(U0)>>(run_nt)};
    }
  };

  template <typename F, typename G, typename X>
  static crane::rebind_t<G, X> run_nt(const ntbox<F, G> &n,
                                      crane::rebind_t<F, X> x) {
    return crane_container_cast<crane::rebind_t<G, X>>(
        n.run_nt(crane_container_cast<F>(std::move(x))));
  }

  template <typename X> static std::optional<X> nt6(const List<X> &a) {
    if (std::holds_alternative<typename List<X>::Nil>(a.v())) {
      return std::optional<X>();
    }
    const auto &[x, _] = std::get<typename List<X>::Cons>(a.v());
    return std::make_optional<X>(x);
  }

  template <typename F> static uint64_t use(F &&h) {
    return [&]() -> uint64_t {
      auto _cs = h(List<uint64_t>::cons(
          6, List<uint64_t>::cons(1, List<uint64_t>::nil())));
      if (_cs.has_value()) {
        const uint64_t &n = *_cs;
        return n;
      }
      return 0;
    }() + [&]() -> uint64_t {
      auto _cs1 = h(List<List<uint64_t>>::nil());
      if (_cs1.has_value()) {
        return 100;
      }
      return 0;
    }();
  }

  static inline const uint64_t t_1 = []() {
    auto r = ntbox<List<crane::obj>, std::optional<crane::obj>>{
        [](const auto &a0) -> std::optional<crane::obj> {
          return nt6<crane::obj>(crane_convert<List<crane::obj>>(a0));
        }};
    return use([=, r = std::move(r)]<typename X>(const List<X> &x)
                   -> std::optional<X> {
      return run_nt<List<crane::obj>, std::optional<crane::obj>, X>(r, x);
    });
  }();
};
