#pragma once
/// @file
/// Network effects (`Mapping.Std.Net`): each operation, and an echo server and
/// client.

#include <algorithm>
#include <cerrno>
#include <crane_itree.h>
#include <csignal>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <memory>
#include <netdb.h>
#include <netinet/in.h>
#include <optional>
#include <string>
#include <string_view>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/types.h>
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

struct Net {
  /// One step of `receive_exactly`, after receiving @p sofar.
  static Sum<std::string, std::optional<std::string>>
  receive_more(const std::shared_ptr<int> &c, int64_t n,
               const std::string &sofar);
  /// The next @p n bytes, all of them. `None` if the other side finishes or
  /// fails before, or @p n is more than `PrimString.max_length` (16777211); the
  /// bytes that did come are then lost.
  static std::optional<std::string>
  receive_exactly(const std::shared_ptr<int> &c, int64_t n);
  /// One step of `receive_all`, after receiving @p sofar.
  static Sum<std::string, std::optional<std::string>>
  receive_rest(const std::shared_ptr<int> &c, int64_t limit,
               const std::string &sofar);
  /// All the bytes until the other side finishes sending. `None` if it fails
  /// before, or sends more than @p limit or `PrimString.max_length` (16777211).
  static std::optional<std::string> receive_all(const std::shared_ptr<int> &c,
                                                int64_t limit);
};

struct NetTest {
  static std::optional<std::shared_ptr<int>> connecting(const std::string &host,
                                                        int64_t port);
  static std::optional<std::shared_ptr<int>> listening(const std::string &host,
                                                       int64_t port);
  static int64_t port_of(const std::shared_ptr<int> &l);
  static std::optional<std::shared_ptr<int>>
  accepting(const std::shared_ptr<int> &l);
  static void stop(const std::shared_ptr<int> &l);
  static bool say(const std::shared_ptr<int> &c, const std::string &s);
  static std::optional<std::string> hear(const std::shared_ptr<int> &c,
                                         int64_t n);
  static void finish(const std::shared_ptr<int> &c);
  static bool patience(const std::shared_ptr<int> &c, int64_t ms);
  static void hang_up(const std::shared_ptr<int> &c);
  static std::optional<std::string> hear_exactly(const std::shared_ptr<int> &c,
                                                 int64_t n);
  static std::optional<std::string> hear_all(const std::shared_ptr<int> &c,
                                             int64_t limit);
  /// Send back all that comes, until the other side has finished: whether it
  /// all was.
  static bool echo(const std::shared_ptr<int> &c);
  /// Echo to the next @p n to connect, one after another: how many heard it
  /// all.
  static uint64_t serve(uint64_t n, const std::shared_ptr<int> &l,
                        uint64_t served);
  /// Send a request, and answer with all that comes back: the example of
  /// `Effect/Net.v`.
  static std::optional<std::string> ask(const std::string &host, int64_t port,
                                        const std::string &request);
};
