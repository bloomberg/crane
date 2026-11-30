#pragma once
/// @file
/// Stress test for block template (\%result) expansion.
///
/// Exercises less-tested code paths:
/// - block templates in fixpoint bodies
/// - block templates inside match arms (monadic)
/// - non-monadic block templates (pure let)
/// - block templates with arguments containing special characters
/// - block templates in option-returning functions
/// - block templates with multiple semicolons in template body

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <string_view>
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

struct BlockTemplateStress {
  /// 1. Block template in a fixpoint body
  static List<std::string> read_n_lines(uint64_t n);
  /// 2. Block template inside a monadic if-then-else
  static std::string conditional_read(bool do_read);
  /// 3. Block template of non-string type (nat) in bind
  static uint64_t read_and_add();
  /// 4. Block template used in multiple match arms
  static std::string branch_read(uint64_t choice);
  /// 5. Block template in nested bind chain with arithmetic
  static uint64_t read_two_nats();
  /// 6. Block template result fed to another function
  static void block_result_as_arg();
  /// 9. Block template with \%a0 inside a fixpoint
  static List<std::string> read_files(const List<std::string> &paths);
  /// 10. Block template interleaved with void calls
  static std::string interleaved_void();
};
