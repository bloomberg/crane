#pragma once
/// @file
/// Mappings performed by statements, at each place their value goes: a
/// variable, a result, nothing, and the inside of an expression; with locals
/// named as the function's own variables are, and arguments that are computed.

#include "crane_fn.h"
#include <atomic>
#include <crane_list.h>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <iterator>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <system_error>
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

enum class Comparison { EQ, LT, GT };

struct MappingStatements {
  static uint64_t declared(bool c, uint64_t x, uint64_t y);
  static uint64_t returned(bool x, uint64_t x0, uint64_t x1);
  static uint64_t nested(bool c, uint64_t sum, uint64_t file);
  static uint64_t twice(uint64_t n);
  static uint64_t in_match(uint64_t n);
  /// Written, appended, and read back, where @p file, `contents` and `ec` are
  /// the program's names.
  static std::string round_trip(const std::string &dir,
                                const std::string &file);
  /// The value of a body used only as an argument, and not at all.
  static void echo(const std::string &path);
  static std::optional<std::string> find_env(const std::string &name);
  static List<std::string> listed(const std::string &d);
  static std::string resolve(const std::string &p);
  /// A path received as a view, of which the file is given a string.
  static std::string viewed(const std::string &path);
  static void twice_viewed(const std::string &path);
  /// The events themselves.
  static std::optional<std::string> event_env(const std::string &name);
  static bool event_exists(const std::string &path);
  static void event_write(const std::string &path);
};
