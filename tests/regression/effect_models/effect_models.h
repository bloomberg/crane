#pragma once
/// @file
/// Programs proved correct in the models of the console, the clock, the
/// environment, and folders (`Monads.ConsoleModel` and its kin), and extracted
/// to be compared with what the proofs say.

#include "shared_block.h"
#include <cerrno>
#include <chrono>
#include <crane_itree.h>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <memory>
#include <optional>
#include <random>
#include <stdexcept>
#include <string>
#include <string_view>
#include <sys/stat.h>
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

struct EffectModels {
  /// Print lines back until an empty one, or the end.
  static void parrot();
  /// Sleep until the steady clock shows @p deadline, ten milliseconds at a
  /// time, and answer with what it shows.
  static int64_t wait_until(int64_t deadline);

  /// Do @p act with @p name set to @p value, and put it back as it was.
  template <typename A, typename F>
  static A with_env(const std::string &name, const std::string &value,
                    F &&act) {
    auto value0 = std::getenv(name.c_str());
    std::optional<std::string> before =
        value0 ? std::optional<std::string>(value0)
               : std::optional<std::string>();
    setenv(name.c_str(), value.c_str(), 1);
    A a = act(std::monostate{});
    {
      if (before.has_value()) {
        const std::string &v = *before;
        setenv(name.c_str(), v.c_str(), 1);
      } else {
        unsetenv(name.c_str());
      }
    }
    return a;
  }

  static std::optional<std::string> home_as(const std::string &value);
  /// A file in a folder of its own: whether it is there, before that is removed
  /// with all in it.
  static bool scratch(const std::string &content);
};
