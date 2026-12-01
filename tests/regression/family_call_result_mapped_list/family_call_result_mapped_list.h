#pragma once
/// @file
/// Crane bug: under <tt>Mapping\.DequeList</tt>, a call's result entering a
/// slot whose
/// type is computed from an index (`den t`) is not converted to the erased
/// shape at all.  `mk n : den (TList TNat) := seq 0 n` is returned as the
/// `std::deque<uint64_t>` it was built as, and the generic consumer, which
/// reads a `std::deque<crane::obj>`, throws `std::bad_any_cast`: the
/// conversion (`box_list_for_family`) skips mapped containers, and nothing
/// else converts them.  A literal of the same type works.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <deque>
#include <memory>
#include <utility>
#include <variant>

struct ListDef {
  /// seq computes the sequence of @p len contiguous integers
  /// that starts at @p start. For instance, `seq 2 3` is `2::3::4::nil`.
  static std::deque<uint64_t> seq(uint64_t start, uint64_t len);
};

struct FamilyCallResultMappedList {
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

  template <typename T1, typename F1>
  static T1 ty_rect(T1 f, F1 &&f0, const ty &t) {
    if (std::holds_alternative<typename ty::TNat>(t.v())) {
      return f;
    } else {
      const auto &[a0] = std::get<typename ty::TList>(t.v());
      return f0(*a0, ty_rect<T1>(std::move(f), f0, *a0));
    }
  }

  template <typename T1, typename F1>
  static T1 ty_rec(T1 f, F1 &&f0, const ty &t) {
    return ty_rect<T1>(std::move(f), f0, t);
  }

  using den = crane::obj;
  static uint64_t size(const ty &t, den n);
  static std::deque<uint64_t> mk(uint64_t n);
  static inline const uint64_t result =
      size(ty::tlist(ty::tnat()), mk(UINT64_C(4)));
};
