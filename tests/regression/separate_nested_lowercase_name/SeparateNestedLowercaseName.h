#pragma once
/// @file
/// Crane bug, found by qedb: an inductive `q` nested in itself through a record
/// whose field is a list of another parametric inductive `f_ q`. In a separate
/// extraction the parametric inductive's struct is named `F_`, but `Q`'s
/// destructor (the loop that releases children) spelled it `f_`: "use of
/// undeclared identifier 'f_'". The inductive head of a local inductive ignored
/// cross-file qualification, which capitalises it everywhere else; it now
/// spells it `F_` too.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

#include "Datatypes.h"

namespace SeparateNestedLowercaseName {
template <typename A> struct F_ {
  // TYPES
  struct FLeaf {};

  struct FNode {
    A a0;
  };

  using variant_t = std::variant<FLeaf, FNode>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  F_() {}

  explicit F_(FLeaf _v) : v_(_v) {}

  explicit F_(FNode _v) : v_(std::move(_v)) {}

  template <typename U>
    requires crane_convertible<A, const U &>
  F_(const F_<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename F_<U>::FLeaf>(_other.v())) {
            return FLeaf{};
          } else {
            const auto &[a0] = std::get<typename F_<U>::FNode>(_other.v());
            return FNode{[&]() -> A {
              if constexpr (crane_convertible<A, const U &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static F_<A> fleaf() { return F_<A>(FLeaf{}); }

  static F_<A> fnode(A a0) { return F_<A>(FNode{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

template <typename A> struct r_ {
  typename Datatypes::template List<F_<A>> r_items;

  // ACCESSORS
  template <typename U>
    requires crane_convertible<U, const A &>
  operator r_<U>() const {
    return {crane_convert<typename Datatypes::template List<F_<U>>>(r_items)};
  }
};

struct Q {
  // TYPES
  struct QNode {
    std::shared_ptr<r_<Q>> a0;
  };

  using variant_t = std::variant<QNode>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Q() {}

  explicit Q(QNode _v) : v_(std::move(_v)) {}

  static Q qnode(r_<Q> a0) {
    return Q(QNode{std::make_shared<r_<Q>>(std::move(a0))});
  }

  // MANIPULATORS
  ~Q() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    crane::small_vector<std::shared_ptr<Q>> _stack = {};
    auto _drain = [&](variant_t &_v) {
      if (auto *_alt = std::get_if<QNode>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          crane::small_vector<std::shared_ptr<Datatypes::List<F_<Q>>>> _hw1;
          if (auto *_ha7 = std::get_if<Datatypes::List<F_<Q>>::Cons>(
                  &_alt->a0->r_items.v_mut())) {
            if (auto *_ha9 = std::get_if<F_<Q>::FNode>(&_ha7->a.v_mut())) {
              _stack.push_back(std::make_shared<Q>(std::move(_ha9->a0)));
            }
            _hw1.push_back(std::move(_ha7->l));
          }
          while (!_hw1.empty()) {
            auto _hw1p = std::move(_hw1.back());
            _hw1.pop_back();
            if (!_hw1p || _hw1p.use_count() != 1) {
              continue;
            }
            std::atomic_thread_fence(std::memory_order_acquire);
            auto &_hw1e = *_hw1p;
            if (auto *_ha3 =
                    std::get_if<Datatypes::List<F_<Q>>::Cons>(&_hw1e.v_mut())) {
              if (auto *_ha5 = std::get_if<F_<Q>::FNode>(&_ha3->a.v_mut())) {
                _stack.push_back(std::make_shared<Q>(std::move(_ha5->a0)));
              }
              _hw1.push_back(std::move(_ha3->l));
            }
          }
          _alt->a0.reset();
        }
      }
    };
    _drain(v_mut());
    while (!_stack.empty()) {
      auto _cur = std::move(_stack.back());
      _stack.pop_back();
      if (_cur.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        _drain(_cur->v_mut());
      }
    }
  }

  Q(const Q &) = default;
  Q &operator=(const Q &) = default;
  Q(Q &&) = default;
  Q &operator=(Q &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  uint64_t count() const {
    const auto &[r] = std::get<QNode>(this->v());
    return r->r_items.length();
  }
};
} // namespace SeparateNestedLowercaseName
