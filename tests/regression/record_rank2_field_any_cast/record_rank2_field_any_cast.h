#pragma once
/// @file
/// A polymorphic constant with an implicit type argument stored in a
/// record field of quantified type, `mkNt (@nt6)`, read back and applied
/// at `nat` and `list nat`.  Expected: 6.  The projection `run_nt` inside
/// the generic lambda took its carrier `G` from the expected result,
/// `std::optional<X>`, instead of at the erased element,
/// `std::optional<crane::obj>`: converting the stored
/// `crane::fn<crane::obj(crane::obj)>` to that record then cast the boxed
/// `std::optional<crane::obj>` to `std::optional<X>` and threw
/// std::bad_any_cast.  Found by Ephyra round 32 (FZ_RANK2).

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename A> struct List;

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
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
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
};

struct RecordRank2FieldAnyCast {
  template <typename F, typename G> struct ntbox {
    crane::fn<G(F)> run_nt;

    // ACCESSORS
    template <typename CraneU0, typename CraneU1>
    operator ntbox<CraneU0, CraneU1>() const {
      return {crane_convert<crane::fn<CraneU1(CraneU0)>>(run_nt)};
    }
  };

  template <typename T1, typename T2, typename T3>
  static crane::rebind_t<T2, T3> run_nt(const ntbox<T1, T2> &n,
                                        crane::rebind_t<T1, T3> x) {
    return crane_container_cast<crane::rebind_t<T2, T3>>(
        n.run_nt(crane_container_cast<T1>(std::move(x))));
  }

  template <typename T1> static std::optional<T1> nt6(const List<T1> &a) {
    if (std::holds_alternative<typename List<T1>::Nil>(a.v())) {
      return std::optional<T1>();
    } else {
      const auto &[a0, _] = std::get<typename List<T1>::Cons>(a.v());
      return std::make_optional<T1>(a0);
    }
  }

  template <typename F0> static uint64_t use(F0 &&h) {
    return [&]() -> uint64_t {
      auto _cs = h(List<uint64_t>::cons(
          UINT64_C(6),
          List<uint64_t>::cons(UINT64_C(1), List<uint64_t>::nil())));
      if (_cs.has_value()) {
        const uint64_t &n = *_cs;
        return n;
      } else {
        return 0;
      }
    }() + [&]() -> uint64_t {
      auto _cs1 = h(List<List<uint64_t>>::nil());
      if (_cs1.has_value()) {
        const List<uint64_t> &_x = *_cs1;
        return 100;
      } else {
        return 0;
      }
    }();
  }

  static inline const uint64_t t_1 = []() {
    return []() {
      auto r = ntbox<crane::obj, crane::obj>{[](const auto &a0)
                                                 -> std::optional<crane::obj> {
        return nt6<crane::obj>(crane_convert<List<crane::obj>>(a0));
      }};
      return use([=, r = std::move(r)]<typename X>(const List<X> &x0_)
                     -> std::optional<X> {
        return run_nt<List<crane::obj>, std::optional<crane::obj>, X>(r, x0_);
      });
    }();
  }();
};
