#pragma once
/// @file
/// Found by Ephyra (round 19). `Crane Bake` under `Set Crane BoxedFields` of a
/// constant whose constructor has a boxed field (`inl [4; 5]` of
/// `sum (list nat) nat`: the `list` field is a `crane::field_box`). The
/// constant is baked and `total = 2`.
///
/// Fixed: the bake driver did not compile ("crane::bake: no way to write a
/// value of this type" for `crane::field_box<List<unsigned long long>>`). The
/// image writer and reader saw through `std::shared_ptr`, `crane::shared_box`
/// and `crane::rc` but not `crane::field_box`; all four are now one `handle`
/// trait in crane_bake.h.

#include "crane_fn.h"
#include "field.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

#include "crane_bake.h"
extern const crane::bake::image crane_baked_choice_2999d3bac477;

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    crane::field<A> a0;
  };

  struct Inr {
    crane::field<B> a0;
  };

  using variant_t = std::variant<Inl, Inr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum() {}

  explicit Sum(Inl _v) : v_(std::move(_v)) {}

  explicit Sum(Inr _v) : v_(std::move(_v)) {}

  static Sum<A, B> inl(A a0) {
    return Sum<A, B>(Inl{crane::field<A>(std::move(a0))});
  }

  static Sum<A, B> inr(B a0) {
    return Sum<A, B>(Inr{crane::field<B>(std::move(a0))});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// Polymorphic lists and some operations
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    crane::field<A> a;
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
    return List<A>(Cons{crane::field<A>(std::move(a)), l.take()});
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

struct BakeBoxedField {
  static inline const Sum<List<uint64_t>, uint64_t> choice =
      crane::bake::read<Sum<List<uint64_t>, uint64_t>>(
          crane_baked_choice_2999d3bac477);
  static inline const uint64_t total = []() {
    auto &&_sv = choice;
    if (std::holds_alternative<Sum<List<uint64_t>, uint64_t>::Inl>(_sv.v())) {
      const auto &[l] = std::get<Sum<List<uint64_t>, uint64_t>::Inl>(_sv.v());
      return crane::unbox(l).length();
    } else {
      const auto &[n] = std::get<Sum<List<uint64_t>, uint64_t>::Inr>(_sv.v());
      return crane::unbox(n);
    }
  }();
};
