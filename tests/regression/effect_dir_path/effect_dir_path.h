#pragma once
/// @file
/// Test: Dir and Path effects with list matching and bool conditionals.
/// Exercises: list_directory IIFE template with list matching, bool results
/// from path effects in conditionals, current_path (zero-arg effect), and
/// chaining path results into other effects.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <iostream>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>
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

struct EffectDirPath {
  /// 1. list_directory result matched — exercises IIFE + list match
  static std::optional<std::string> first_file(const std::string &path);
  /// 2. current_path (zero args) chained to env
  static void save_cwd();
  /// 3. is_directory bool result used in conditional with effects in arms
  static std::optional<std::string> check_and_list(const std::string &path);
  /// 4. Path effect result chained to print
  static void show_absolute(const std::string &path);
  /// 5. Multiple bool effects composed
  static std::string classify_path(const std::string &path);
  /// 6. create_directory bool result explicitly bound and used
  static std::string create_and_report(const std::string &path);
  /// 7. Recursive function counting list items from list_directory
  static uint64_t count_entries(const List<std::string> &dirs, uint64_t acc);
  /// 8. remove_directory (returns bool but treated as unit in bind)
  static void cleanup(const std::string &path);
};
