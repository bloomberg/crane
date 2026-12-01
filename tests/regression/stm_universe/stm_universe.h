#pragma once
/// @file
/// Justine Frank's STM tests over the TVars of her universe pattern (her
/// <tt>tests/monadic/stm/STMtest\.v</tt> on `justine/stm`), on the unified
/// pattern: one transaction per step, the value types given by a small
/// type universe `D` through <tt>ST\.Code</tt> instances, the programs
/// polymorphic
/// in their <tt>STM\.TVars</tt>.  Code `0` holds `D Nat`, every other code
/// `D (List Nat)`, which reduce to `nat` and `list nat` at the TVars'
/// types: a value-indexed family defined by a fixpoint reduces at a closed
/// index, skipped or not.  The same programs run in the reference model,
/// <tt>STM\.run</tt>, by `vm_compute`, and in C++.  Expected: 4, 5, 5, 6, 7.

#include "crane_fn.h"
#include "obj.h"
#include "shared_block.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <stm_adapter.h>
#include <type_traits>
#include <utility>
#include <variant>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

template <typename A> struct List;
enum class TVars;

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

  /// Concatenation of two lists
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0, a1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(a0, nullptr);
        List<A> &_node =
            (_write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        _loop_self = crane_raw(a1);
        continue;
      }
    }
    return std::move(*_root);
  }
};

/// The type a program sees: TVars holding values of a type.
enum class TVars { BUILD_TVARS };

struct STM {
  /// Apply @p f to the value of @p x in place.
  ///
  /// @tparam F1 callable for parameter @p f
  template <typename T1 = void, typename T3, typename F1>
    requires std::is_invocable_r_v<T3, F1 &, T3 &&>
  static void modify_tvar(const stm::TVar<T3> &x, F1 &&f);
};

struct STMUniverse {
  static uint64_t basic_read(uint64_t x);
  static uint64_t basic_write(uint64_t x);
  static uint64_t increment(uint64_t x);
  static uint64_t write_read(uint64_t x);
  static void stm_enqueue(const stm::TVar<List<uint64_t>> &q, uint64_t x);
  static uint64_t stm_dequeue(const stm::TVar<List<uint64_t>> &q);
  static std::optional<uint64_t>
  stm_tryDequeue(const stm::TVar<List<uint64_t>> &q);
  static uint64_t io_queue_roundtrip(uint64_t x, uint64_t y);
  static uint64_t stm_orElse_retry_example();
};

template <typename T1, typename T3, typename F1>
  requires std::is_invocable_r_v<T3, F1 &, T3 &&>
void STM::modify_tvar(const stm::TVar<T3> &x, F1 &&f) {
  T3 v = stm::readTVar(x);
  stm::writeTVar(x, f(std::move(v)));
}
