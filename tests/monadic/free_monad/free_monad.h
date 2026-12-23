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
      crane::obj a0;
    };

    struct Bind {
      std::shared_ptr<IO> a0;
      crane::fn<IO(crane::obj)> a1;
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

    static IO pure(crane::obj a0) { return IO(Pure{std::move(a0)}); }

    static IO bind(crane::shared_child_slot<IO> a0,
                   crane::fn<IO(crane::obj)> a1) {
      return IO(Bind{a0.take(), std::move(a1)});
    }

    static IO get_line() { return IO(Get_line{}); }

    static IO print(std::string a0) { return IO(Print{std::move(a0)}); }

    // MANIPULATORS
    ~IO() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<IO> {
        if (auto *_alt = std::get_if<Bind>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a0);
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
  static P
  IO_rect(const std::type_identity_t<crane::fn<P(crane::obj)>> &pure0,
          const std::type_identity_t<crane::fn<
              P(IO, P, crane::fn<IO(crane::obj)>,
                crane::fn<P(crane::obj)>)>> &bind0,
          P get_line0,
          const std::type_identity_t<crane::fn<P(std::string)>> &print0,
          const IO &i) {
    if (std::holds_alternative<IO::Pure>(i.v())) {
      const auto &[a] = std::get<IO::Pure>(i.v());
      return crane_any_cast<P>(
          crane_call_erased(pure0, crane_any_cast<crane::obj>(a)));
    } else if (std::holds_alternative<IO::Bind>(i.v())) {
      const auto &[i0, i1] = std::get<IO::Bind>(i.v());
      return crane_any_cast<P>(bind0(
          *i0,
          IO_rect<P>(crane_erase_fn<P>(pure0), bind0, get_line0, print0, *i0),
          i1, [=, bind0 = bind0, i1 = i1, print0 = print0, pure0 = pure0](
                  const auto &x) {
                return IO_rect<P>(crane_erase_fn<P>(pure0), bind0, get_line0,
                                  print0, i1(x));
              }));
    } else if (std::holds_alternative<IO::Get_line>(i.v())) {
      return get_line0;
    } else {
      const auto &[s] = std::get<IO::Print>(i.v());
      return print0(s);
    }
  }

  template <typename P, typename F, typename G, typename H>
  static P IO_rec(F &&pure0, G &&bind0, P get_line0, H &&print0, const IO &i) {
    return IO_rect<P>(crane_erase_fn<P>(pure0), bind0, std::move(get_line0),
                      print0, i);
  }

  static inline const IO test = IO::pure(Unit::TT);
};
