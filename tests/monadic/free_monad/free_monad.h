#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <string>
#include <utility>
#include <variant>

/// `unit` is a singleton datatype with sole inhabitant `tt`.
enum class Unit { TT };

struct FreeMonad {
  struct IO {
    // TYPES
    struct Pure {
      crane::obj a;
    };

    struct Bind {
      std::shared_ptr<IO> a;
      crane::fn<IO(crane::obj)> b;
    };

    struct Get_line {};

    struct Print {
      std::string a0;
    };

    using variant_t = std::variant<Pure, Bind, Get_line, Print>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    IO() {}

    explicit IO(Pure _v) : v_(std::move(_v)) {}

    explicit IO(Bind _v) : v_(std::move(_v)) {}

    explicit IO(Get_line _v) : v_(_v) {}

    explicit IO(Print _v) : v_(std::move(_v)) {}

    static IO pure(crane::obj a) { return IO(Pure{std::move(a)}); }

    static IO bind(crane::shared_child_slot<IO> a,
                   crane::fn<IO(crane::obj)> b) {
      return IO(Bind{a.take(), std::move(b)});
    }

    static IO get_line() { return IO(Get_line{}); }

    static IO print(std::string a0) { return IO(Print{std::move(a0)}); }

    // MANIPULATORS
    ~IO() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<IO> {
        if (auto *_alt = std::get_if<Bind>(&_v)) {
          if (_alt->a && _alt->a.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a);
          }
        }
        return nullptr;
      };
      std::shared_ptr<IO> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    IO(const IO &) = default;
    IO &operator=(const IO &) = default;
    IO(IO &&) = default;
    IO &operator=(IO &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P>
  static P IO_rect(
      const std::type_identity_t<crane::fn<P(crane::obj)>> &f,
      const std::type_identity_t<crane::fn<
          P(IO, P, crane::fn<IO(crane::obj)>, crane::fn<P(crane::obj)>)>> &f0,
      P f1, const std::type_identity_t<crane::fn<P(std::string)>> &f2,
      const IO &i) {
    if (std::holds_alternative<IO::Pure>(i.v())) {
      const auto &[a] = std::get<IO::Pure>(i.v());
      return crane_any_cast<P>(
          crane_call_erased(f, crane_any_cast<crane::obj>(a)));
    } else if (std::holds_alternative<IO::Bind>(i.v())) {
      const auto &[i0, i1] = std::get<IO::Bind>(i.v());
      return crane_any_cast<P>(
          f0(*i0, IO_rect<P>(crane_erase_fn<P>(f), f0, f1, f2, *i0), i1,
             [=, f = f, f0 = f0, f2 = f2, i1 = i1](const auto &a) {
               return IO_rect<P>(crane_erase_fn<P>(f), f0, f1, f2, i1(a));
             }));
    } else if (std::holds_alternative<IO::Get_line>(i.v())) {
      return f1;
    } else {
      const auto &[s] = std::get<IO::Print>(i.v());
      return f2(s);
    }
  }

  template <typename P>
  static P IO_rec(
      const std::type_identity_t<crane::fn<P(crane::obj)>> &f,
      const std::type_identity_t<crane::fn<
          P(IO, P, crane::fn<IO(crane::obj)>, crane::fn<P(crane::obj)>)>> &f0,
      P f1, const std::type_identity_t<crane::fn<P(std::string)>> &f2,
      const IO &i) {
    if (std::holds_alternative<IO::Pure>(i.v())) {
      const auto &[a] = std::get<IO::Pure>(i.v());
      return crane_any_cast<P>(
          crane_call_erased(f, crane_any_cast<crane::obj>(a)));
    } else if (std::holds_alternative<IO::Bind>(i.v())) {
      const auto &[i0, i1] = std::get<IO::Bind>(i.v());
      return crane_any_cast<P>(
          f0(*i0, IO_rec<P>(crane_erase_fn<P>(f), f0, f1, f2, *i0), i1,
             [=, f = f, f0 = f0, f2 = f2, i1 = i1](const auto &a) {
               return IO_rec<P>(crane_erase_fn<P>(f), f0, f1, f2, i1(a));
             }));
    } else if (std::holds_alternative<IO::Get_line>(i.v())) {
      return f1;
    } else {
      const auto &[s] = std::get<IO::Print>(i.v());
      return f2(s);
    }
  }

  static inline const IO test = IO::pure(Unit::TT);
};
