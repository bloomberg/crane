#pragma once
/// @file
/// Programs with several effects, proved correct in the world that has them all
/// (`Model.System`) by the rules and theorems of each.

#include "shared_block.h"
#include <algorithm>
#include <atomic>
#include <chrono>
#include <crane_args.h>
#include <crane_itree.h>
#include <crane_list.h>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <ios>
#include <iostream>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>
#include <thread>
#include <utility>
#include <variant>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`.
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    A a0;
  };

  struct Inr {
    B a0;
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

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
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

struct File {
  /// The @p count bytes from the one numbered @p n: fewer where the file ends
  /// first (`read_bytes`).
  static std::string read_bytes_at(const std::shared_ptr<std::fstream> &f,
                                   int64_t n, int64_t count);
  /// Overwrite the bytes from the one numbered @p n by those of @p s.
  static bool write_bytes_at(const std::shared_ptr<std::fstream> &f, int64_t n,
                             const std::string &s);
  /// How many bytes are moved at a time.
  static constexpr int64_t block_size = INT64_C(65536);
  /// One step of moving the bytes numbered @p n to `stop - 1` of @p f on by
  /// @p gap, from the last block to the first, so that none is overwritten
  /// before it is read. Answers with the @p stop of the next step, or whether
  /// all were moved.
  static Sum<int64_t, bool> move_up(const std::shared_ptr<std::fstream> &f,
                                    int64_t n, int64_t gap, int64_t stop);
  /// Insert the bytes of @p s into the file at @p path, before the byte
  /// numbered @p n, which comes after them with all that follow it. Past the
  /// end, the bytes between are zero. `false` if there is no such file, or it
  /// could not all be written.
  static bool insert_into_file(const std::string &path, int64_t n,
                               const std::string &s);
};

struct SystemModelTest {
  /// Put the second argument before the text of the file that the first names,
  /// and say whether that was done.
  static void add_header();
  /// Print a line of the input, @p delay milliseconds later.
  static int64_t slow_echo(int64_t delay);
};
