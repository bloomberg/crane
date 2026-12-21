#pragma once
/// @file
/// Byte-level file effects (`Mapping.Std.File`): each operation alone, and
/// small programs that edit files in place.

#include "crane_fn.h"
#include "small_vector.h"
#include <algorithm>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <ios>
#include <memory>
#include <optional>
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

struct File {
  /// The byte numbered @p n, or `None` past the end.
  static std::optional<int64_t>
  read_byte_at(const std::shared_ptr<std::fstream> &f, int64_t n);
  /// The @p count bytes from the one numbered @p n: fewer where the file ends
  /// first (`read_bytes`).
  static std::string read_bytes_at(const std::shared_ptr<std::fstream> &f,
                                   int64_t n, int64_t count);
  /// Overwrite the byte numbered @p n by @p b modulo 256.
  static bool write_byte_at(const std::shared_ptr<std::fstream> &f, int64_t n,
                            int64_t b);
  /// Overwrite the bytes from the one numbered @p n by those of @p s.
  static bool write_bytes_at(const std::shared_ptr<std::fstream> &f, int64_t n,
                             const std::string &s);
};

struct FileBytes {
  static std::optional<std::shared_ptr<std::fstream>>
  reading(const std::string &path);
  static std::optional<std::shared_ptr<std::fstream>>
  editing(const std::string &path);
  static std::optional<std::shared_ptr<std::fstream>>
  appending(const std::string &path);
  static std::optional<std::shared_ptr<std::fstream>>
  creating(const std::string &path);
  static std::optional<std::shared_ptr<std::fstream>>
  creating_new(const std::string &path);
  static void closing(const std::shared_ptr<std::fstream> &f);
  static int64_t tell(const std::shared_ptr<std::fstream> &f);
  static int64_t length_of(const std::shared_ptr<std::fstream> &f);
  static bool go_to(const std::shared_ptr<std::fstream> &f, int64_t n);
  static bool go_from_end(const std::shared_ptr<std::fstream> &f, int64_t n);
  static bool go_on(const std::shared_ptr<std::fstream> &f, int64_t n);
  static bool go_back(const std::shared_ptr<std::fstream> &f, int64_t n);
  static std::optional<int64_t> next(const std::shared_ptr<std::fstream> &f);
  static std::optional<int64_t> peek(const std::shared_ptr<std::fstream> &f);
  static std::string take(const std::shared_ptr<std::fstream> &f, int64_t n);
  static std::optional<std::string>
  line(const std::shared_ptr<std::fstream> &f);
  static bool put(const std::shared_ptr<std::fstream> &f, int64_t b);
  static bool write(const std::shared_ptr<std::fstream> &f,
                    const std::string &s);
  static std::optional<int64_t> next_at(const std::shared_ptr<std::fstream> &f,
                                        int64_t n);
  static std::string take_at(const std::shared_ptr<std::fstream> &f, int64_t n,
                             int64_t count);
  static bool put_at(const std::shared_ptr<std::fstream> &f, int64_t n,
                     int64_t b);
  static bool write_at(const std::shared_ptr<std::fstream> &f, int64_t n,
                       const std::string &s);
  static std::optional<int64_t> size(const std::string &path);
  static bool resize(const std::string &path, int64_t n);
  static bool copy(const std::string &source, const std::string &target);
  static bool rename(const std::string &source, const std::string &target);
  /// Results nothing reads, and events performed directly.
  static void replace_first(const std::shared_ptr<std::fstream> &f, int64_t b);
  /// Set the version byte, the fifth of the file, unless it is newer: the
  /// example of `Effect/File.v`.
  static bool upgrade(const std::string &path);
  /// Exclusive-or each of the next @p fuel bytes with @p key, each in its
  /// place.
  static uint64_t mask_from(uint64_t fuel,
                            const std::shared_ptr<std::fstream> &f, int64_t key,
                            uint64_t done);
  /// Reverse the bytes numbered @p low to `high - 1`, swapping from both ends.
  static void reverse_between(uint64_t fuel,
                              const std::shared_ptr<std::fstream> &f,
                              int64_t low, int64_t high);
  static bool reverse_file(const std::string &path, uint64_t fuel);
  /// The lines of a file, at most @p fuel.
  static List<std::string> lines_from(uint64_t fuel,
                                      const std::shared_ptr<std::fstream> &f);
  /// A little-endian number of two bytes, at @p n.
  static std::optional<int64_t>
  read_u16_at(const std::shared_ptr<std::fstream> &f, int64_t n);
};
