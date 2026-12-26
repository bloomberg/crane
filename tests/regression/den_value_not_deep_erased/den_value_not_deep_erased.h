#pragma once
/// @file
/// Crane bug: a value of a type computed from an index, `den t`, is not erased
/// all the way down where it is produced, and the generic consumer that reads
/// it back throws `std::bad_any_cast`. `size` reads a `den (TList a)` as a
/// `List<crane::obj>`, since `den a` has no static type; but
/// - the result of a call, `mk n : den (TList TNat) := seq 0 n`, is stored as
/// the `List<uint64_t>` it was built as;
/// - the nested literal `[[1;2];[3]] : den (TList (TList TNat))` is built as
/// `List<List<crane::obj>>`, erased at the leaves but not at the inner lists. A
/// one-level literal at `den (TList TNat)` is erased correctly.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

template <typename A> struct List;

struct ListDef {
  /// `seq` computes the sequence of @p len contiguous integers that starts at
  /// @p start. For instance, `seq 2 3` is `2::3::4::nil`.
  static List<uint64_t> seq(uint64_t start, uint64_t len);
};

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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }
};

struct DenValueNotDeepErased {
  struct ty {
    // TYPES
    struct TNat {};

    struct TList {
      std::shared_ptr<ty> a0;
    };

    using variant_t = std::variant<TNat, TList>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ty() {}

    explicit ty(TNat _v) : v_(_v) {}

    explicit ty(TList _v) : v_(std::move(_v)) {}

    static ty tnat() { return ty(TNat{}); }

    static ty tlist(crane::shared_child_slot<ty> a0) {
      return ty(TList{a0.take()});
    }

    // MANIPULATORS
    ~ty() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<ty> {
        if (auto *_alt = std::get_if<TList>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a0);
          }
        }
        return nullptr;
      };
      std::shared_ptr<ty> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    ty(const ty &) = default;
    ty &operator=(const ty &) = default;
    ty(ty &&) = default;
    ty &operator=(ty &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
  static P ty_rect(P tNat, F &&tList, const ty &t) {
    if (std::holds_alternative<ty::TNat>(t.v())) {
      return tNat;
    }
    const auto &[t0] = std::get<ty::TList>(t.v());
    return tList(*t0, ty_rect<P>(std::move(tNat), tList, *t0));
  }

  template <typename P, typename F>
  static P ty_rec(P tNat, F &&tList, const ty &t) {
    return ty_rect<P>(std::move(tNat), tList, t);
  }

  using den = crane::obj;
  static uint64_t size(const ty &t, den n);
  static den mk(uint64_t n);
  static inline const uint64_t from_call = size(ty::tlist(ty::tnat()), mk(4));
  static inline const den nested = List<crane::obj>::cons(
      List<crane::obj>::cons(
          UINT64_C(1),
          List<crane::obj>::cons(UINT64_C(2), List<crane::obj>::nil())),
      List<crane::obj>::cons(
          List<crane::obj>::cons(UINT64_C(3), List<crane::obj>::nil()),
          List<crane::obj>::nil()));
  static inline const uint64_t from_nested =
      size(ty::tlist(ty::tlist(ty::tnat())), nested);
};
