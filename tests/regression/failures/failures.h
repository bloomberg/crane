#pragma once
/// @file
/// The operations that say whether they could, whose names start with `try_`:
/// programs that tell a failure from an empty answer, proved correct in the
/// models and run where the operations do fail.

#include <atomic>
#include <cerrno>
#include <crane_itree.h>
#include <crane_list.h>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <fcntl.h>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <memory>
#include <optional>
#include <random>
#include <string>
#include <string_view>
#include <sys/stat.h>
#include <system_error>
#include <unistd.h>
#include <utility>
#include <variant>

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

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

enum class Comparison { EQ, LT, GT };

struct Datatypes {
  template <typename A, typename B, typename F>
  static std::optional<B> option_map(F &&f, const std::optional<A> &o);
};

struct FailuresTest {
  /// Print every line of the input, the empty ones too.
  static void copy_lines();
  /// Print the file at @p path, or that it cannot be read.
  static bool show(const std::string &path);
  /// Put @p s in the file at @p path, and say whether it can be read there.
  static bool save(const std::string &path, const std::string &s);
  /// Each by itself.
  static std::optional<std::string> read_it(const std::string &path);
  static std::optional<int64_t> length_of(const std::string &path);
  static bool write_it(const std::string &path, const std::string &s);
  static bool append_it(const std::string &path, const std::string &s);
  static bool remove_it(const std::string &path);
  static std::optional<uint64_t> how_many(const std::string &path);
  static std::optional<std::string> here();
  static std::optional<std::string> find_it(const std::string &path);
  static std::optional<std::string> from_here(const std::string &path);
  static std::optional<std::string> from_root(const std::string &path);
  static bool set_it(const std::string &name, const std::string &value);
  static bool unset_it(const std::string &name);
  static std::optional<std::string> new_file(const std::string &prefix);
  static std::optional<std::string> new_folder(const std::string &prefix);
  /// The answers left aside.
  static void careless(const std::string &path);
};

template <typename A, typename B, typename F>
std::optional<B> Datatypes::option_map(F &&f, const std::optional<A> &o) {
  if (o.has_value()) {
    const A &a = *o;
    return std::make_optional<B>(f(a));
  }
  return std::optional<B>();
}
