#pragma once
/// @file
/// ## Hexadecimal numbers

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

#include "Decimal.h"

namespace Hexadecimal {
struct Uint;

struct Little {
  /// Successor of little-endian numbers
  static Uint succ(const Uint &d);
  /// Doubling little-endian numbers
  static Uint double_(const Uint &d);
  static Uint succ_double(const Uint &d);
};

/// Unsigned integers are just lists of digits. For instance, sixteen is (D1 (D0
/// Nil))
struct Uint {
  // TYPES
  struct Nil {};

  struct D0 {
    std::shared_ptr<Uint> a0;
  };

  struct D1 {
    std::shared_ptr<Uint> a0;
  };

  struct D2 {
    std::shared_ptr<Uint> a0;
  };

  struct D3 {
    std::shared_ptr<Uint> a0;
  };

  struct D4 {
    std::shared_ptr<Uint> a0;
  };

  struct D5 {
    std::shared_ptr<Uint> a0;
  };

  struct D6 {
    std::shared_ptr<Uint> a0;
  };

  struct D7 {
    std::shared_ptr<Uint> a0;
  };

  struct D8 {
    std::shared_ptr<Uint> a0;
  };

  struct D9 {
    std::shared_ptr<Uint> a0;
  };

  struct Da {
    std::shared_ptr<Uint> a0;
  };

  struct Db {
    std::shared_ptr<Uint> a0;
  };

  struct Dc {
    std::shared_ptr<Uint> a0;
  };

  struct Dd {
    std::shared_ptr<Uint> a0;
  };

  struct De {
    std::shared_ptr<Uint> a0;
  };

  struct Df {
    std::shared_ptr<Uint> a0;
  };

  using variant_t = std::variant<Nil, D0, D1, D2, D3, D4, D5, D6, D7, D8, D9,
                                 Da, Db, Dc, Dd, De, Df>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Uint() {}

  explicit Uint(Nil _v) : v_(_v) {}

  explicit Uint(D0 _v) : v_(std::move(_v)) {}

  explicit Uint(D1 _v) : v_(std::move(_v)) {}

  explicit Uint(D2 _v) : v_(std::move(_v)) {}

  explicit Uint(D3 _v) : v_(std::move(_v)) {}

  explicit Uint(D4 _v) : v_(std::move(_v)) {}

  explicit Uint(D5 _v) : v_(std::move(_v)) {}

  explicit Uint(D6 _v) : v_(std::move(_v)) {}

  explicit Uint(D7 _v) : v_(std::move(_v)) {}

  explicit Uint(D8 _v) : v_(std::move(_v)) {}

  explicit Uint(D9 _v) : v_(std::move(_v)) {}

  explicit Uint(Da _v) : v_(std::move(_v)) {}

  explicit Uint(Db _v) : v_(std::move(_v)) {}

  explicit Uint(Dc _v) : v_(std::move(_v)) {}

  explicit Uint(Dd _v) : v_(std::move(_v)) {}

  explicit Uint(De _v) : v_(std::move(_v)) {}

  explicit Uint(Df _v) : v_(std::move(_v)) {}

  static Uint nil() { return Uint(Nil{}); }

  static Uint d0(crane::shared_child_slot<Uint> a0) {
    return Uint(D0{a0.take()});
  }

  static Uint d1(crane::shared_child_slot<Uint> a0) {
    return Uint(D1{a0.take()});
  }

  static Uint d2(crane::shared_child_slot<Uint> a0) {
    return Uint(D2{a0.take()});
  }

  static Uint d3(crane::shared_child_slot<Uint> a0) {
    return Uint(D3{a0.take()});
  }

  static Uint d4(crane::shared_child_slot<Uint> a0) {
    return Uint(D4{a0.take()});
  }

  static Uint d5(crane::shared_child_slot<Uint> a0) {
    return Uint(D5{a0.take()});
  }

  static Uint d6(crane::shared_child_slot<Uint> a0) {
    return Uint(D6{a0.take()});
  }

  static Uint d7(crane::shared_child_slot<Uint> a0) {
    return Uint(D7{a0.take()});
  }

  static Uint d8(crane::shared_child_slot<Uint> a0) {
    return Uint(D8{a0.take()});
  }

  static Uint d9(crane::shared_child_slot<Uint> a0) {
    return Uint(D9{a0.take()});
  }

  static Uint da(crane::shared_child_slot<Uint> a0) {
    return Uint(Da{a0.take()});
  }

  static Uint db(crane::shared_child_slot<Uint> a0) {
    return Uint(Db{a0.take()});
  }

  static Uint dc(crane::shared_child_slot<Uint> a0) {
    return Uint(Dc{a0.take()});
  }

  static Uint dd(crane::shared_child_slot<Uint> a0) {
    return Uint(Dd{a0.take()});
  }

  static Uint de(crane::shared_child_slot<Uint> a0) {
    return Uint(De{a0.take()});
  }

  static Uint df(crane::shared_child_slot<Uint> a0) {
    return Uint(Df{a0.take()});
  }

  // MANIPULATORS
  ~Uint() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Uint> {
      if (auto *_alt = std::get_if<D0>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D1>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D2>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D3>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D4>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D5>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D6>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D7>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D8>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D9>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<Da>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<Db>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<Dc>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<Dd>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<De>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<Df>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Uint> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Uint(const Uint &) = default;
  Uint &operator=(const Uint &) = default;
  Uint(Uint &&) = default;
  Uint &operator=(Uint &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  template <typename P, typename F1, typename F2, typename F3, typename F4,
            typename F5, typename F6, typename F7, typename F8, typename F9,
            typename F10, typename F11, typename F12, typename F13,
            typename F14, typename F15, typename F16>
  P uint_rect(P f, F1 &&f0, F2 &&f1, F3 &&f2, F4 &&f3, F5 &&f4, F6 &&f5,
              F7 &&f6, F8 &&f7, F9 &&f8, F10 &&f9, F11 &&f10, F12 &&f11,
              F13 &&f12, F14 &&f13, F15 &&f14, F16 &&f15) const {
    const Uint *_self = this;

    // Explicit stack for the non-tail recursion of uint_rect.
    struct _call {
      const Uint *_self;
    };

    struct _after_uint_rect {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D1 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D2 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D3 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D4 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D5 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D6 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D7 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D8 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D9 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_Da {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_Db {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_Dc {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_Dd {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_De {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_Df {
      std::shared_ptr<Uint> u0;
    };

    using _frame = std::variant<
        _call, _after_uint_rect, _after_uint_rect_in_D1, _after_uint_rect_in_D2,
        _after_uint_rect_in_D3, _after_uint_rect_in_D4, _after_uint_rect_in_D5,
        _after_uint_rect_in_D6, _after_uint_rect_in_D7, _after_uint_rect_in_D8,
        _after_uint_rect_in_D9, _after_uint_rect_in_Da, _after_uint_rect_in_Db,
        _after_uint_rect_in_Dc, _after_uint_rect_in_Dd, _after_uint_rect_in_De,
        _after_uint_rect_in_Df>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        auto &&_sv = *_self;
        if (std::holds_alternative<Uint::Nil>(_sv.v())) {
          _result = f;
        } else if (std::holds_alternative<Uint::D0>(_sv.v())) {
          const auto &[u0] = std::get<Uint::D0>(_sv.v());
          _stack.emplace_back(_after_uint_rect{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<Uint::D1>(_sv.v())) {
          const auto &[u0] = std::get<Uint::D1>(_sv.v());
          _stack.emplace_back(_after_uint_rect_in_D1{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<Uint::D2>(_sv.v())) {
          const auto &[u0] = std::get<Uint::D2>(_sv.v());
          _stack.emplace_back(_after_uint_rect_in_D2{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<Uint::D3>(_sv.v())) {
          const auto &[u0] = std::get<Uint::D3>(_sv.v());
          _stack.emplace_back(_after_uint_rect_in_D3{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<Uint::D4>(_sv.v())) {
          const auto &[u0] = std::get<Uint::D4>(_sv.v());
          _stack.emplace_back(_after_uint_rect_in_D4{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<Uint::D5>(_sv.v())) {
          const auto &[u0] = std::get<Uint::D5>(_sv.v());
          _stack.emplace_back(_after_uint_rect_in_D5{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<Uint::D6>(_sv.v())) {
          const auto &[u0] = std::get<Uint::D6>(_sv.v());
          _stack.emplace_back(_after_uint_rect_in_D6{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<Uint::D7>(_sv.v())) {
          const auto &[u0] = std::get<Uint::D7>(_sv.v());
          _stack.emplace_back(_after_uint_rect_in_D7{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<Uint::D8>(_sv.v())) {
          const auto &[u0] = std::get<Uint::D8>(_sv.v());
          _stack.emplace_back(_after_uint_rect_in_D8{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<Uint::D9>(_sv.v())) {
          const auto &[u0] = std::get<Uint::D9>(_sv.v());
          _stack.emplace_back(_after_uint_rect_in_D9{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<Uint::Da>(_sv.v())) {
          const auto &[u0] = std::get<Uint::Da>(_sv.v());
          _stack.emplace_back(_after_uint_rect_in_Da{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<Uint::Db>(_sv.v())) {
          const auto &[u0] = std::get<Uint::Db>(_sv.v());
          _stack.emplace_back(_after_uint_rect_in_Db{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<Uint::Dc>(_sv.v())) {
          const auto &[u0] = std::get<Uint::Dc>(_sv.v());
          _stack.emplace_back(_after_uint_rect_in_Dc{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<Uint::Dd>(_sv.v())) {
          const auto &[u0] = std::get<Uint::Dd>(_sv.v());
          _stack.emplace_back(_after_uint_rect_in_Dd{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<Uint::De>(_sv.v())) {
          const auto &[u0] = std::get<Uint::De>(_sv.v());
          _stack.emplace_back(_after_uint_rect_in_De{u0});
          _stack.emplace_back(_call{u0.get()});
        } else {
          const auto &[u0] = std::get<Uint::Df>(_sv.v());
          _stack.emplace_back(_after_uint_rect_in_Df{u0});
          _stack.emplace_back(_call{u0.get()});
        }
      } else if (std::holds_alternative<_after_uint_rect>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect>(_popped));
        _stack.pop_back();
        _result = f0(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D1>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D1>(_popped));
        _stack.pop_back();
        _result = f1(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D2>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D2>(_popped));
        _stack.pop_back();
        _result = f2(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D3>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D3>(_popped));
        _stack.pop_back();
        _result = f3(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D4>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D4>(_popped));
        _stack.pop_back();
        _result = f4(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D5>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D5>(_popped));
        _stack.pop_back();
        _result = f5(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D6>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D6>(_popped));
        _stack.pop_back();
        _result = f6(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D7>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D7>(_popped));
        _stack.pop_back();
        _result = f7(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D8>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D8>(_popped));
        _stack.pop_back();
        _result = f8(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D9>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D9>(_popped));
        _stack.pop_back();
        _result = f9(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_Da>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_Da>(_popped));
        _stack.pop_back();
        _result = f10(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_Db>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_Db>(_popped));
        _stack.pop_back();
        _result = f11(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_Dc>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_Dc>(_popped));
        _stack.pop_back();
        _result = f12(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_Dd>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_Dd>(_popped));
        _stack.pop_back();
        _result = f13(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_De>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_De>(_popped));
        _stack.pop_back();
        _result = f14(*u0, std::move(_result));
      } else {
        auto [u0] = std::move(std::get<_after_uint_rect_in_Df>(_popped));
        _stack.pop_back();
        _result = f15(*u0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F1, typename F2, typename F3, typename F4,
            typename F5, typename F6, typename F7, typename F8, typename F9,
            typename F10, typename F11, typename F12, typename F13,
            typename F14, typename F15, typename F16>
  P uint_rec(P f, F1 &&f0, F2 &&f1, F3 &&f2, F4 &&f3, F5 &&f4, F6 &&f5, F7 &&f6,
             F8 &&f7, F9 &&f8, F10 &&f9, F11 &&f10, F12 &&f11, F13 &&f12,
             F14 &&f13, F15 &&f14, F16 &&f15) const {
    return this->template uint_rect<P>(std::move(f), f0, f1, f2, f3, f4, f5, f6,
                                       f7, f8, f9, f10, f11, f12, f13, f14,
                                       f15);
  }

  bool uint_beq(const Uint &y) const {
    // Tail recursion as a loop.
    const Uint *cur = this;
    const Uint *cur_y = &y;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Uint::Nil>(_sv.v())) {
        if (std::holds_alternative<Uint::Nil>(cur_y->v())) {
          return true;
        } else {
          return false;
        }
      } else if (std::holds_alternative<Uint::D0>(_sv.v())) {
        const auto &[x0] = std::get<Uint::D0>(_sv.v());
        if (std::holds_alternative<Uint::D0>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::D0>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      } else if (std::holds_alternative<Uint::D1>(_sv.v())) {
        const auto &[x0] = std::get<Uint::D1>(_sv.v());
        if (std::holds_alternative<Uint::D1>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::D1>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      } else if (std::holds_alternative<Uint::D2>(_sv.v())) {
        const auto &[x0] = std::get<Uint::D2>(_sv.v());
        if (std::holds_alternative<Uint::D2>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::D2>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      } else if (std::holds_alternative<Uint::D3>(_sv.v())) {
        const auto &[x0] = std::get<Uint::D3>(_sv.v());
        if (std::holds_alternative<Uint::D3>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::D3>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      } else if (std::holds_alternative<Uint::D4>(_sv.v())) {
        const auto &[x0] = std::get<Uint::D4>(_sv.v());
        if (std::holds_alternative<Uint::D4>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::D4>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      } else if (std::holds_alternative<Uint::D5>(_sv.v())) {
        const auto &[x0] = std::get<Uint::D5>(_sv.v());
        if (std::holds_alternative<Uint::D5>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::D5>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      } else if (std::holds_alternative<Uint::D6>(_sv.v())) {
        const auto &[x0] = std::get<Uint::D6>(_sv.v());
        if (std::holds_alternative<Uint::D6>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::D6>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      } else if (std::holds_alternative<Uint::D7>(_sv.v())) {
        const auto &[x0] = std::get<Uint::D7>(_sv.v());
        if (std::holds_alternative<Uint::D7>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::D7>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      } else if (std::holds_alternative<Uint::D8>(_sv.v())) {
        const auto &[x0] = std::get<Uint::D8>(_sv.v());
        if (std::holds_alternative<Uint::D8>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::D8>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      } else if (std::holds_alternative<Uint::D9>(_sv.v())) {
        const auto &[x0] = std::get<Uint::D9>(_sv.v());
        if (std::holds_alternative<Uint::D9>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::D9>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      } else if (std::holds_alternative<Uint::Da>(_sv.v())) {
        const auto &[x0] = std::get<Uint::Da>(_sv.v());
        if (std::holds_alternative<Uint::Da>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::Da>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      } else if (std::holds_alternative<Uint::Db>(_sv.v())) {
        const auto &[x0] = std::get<Uint::Db>(_sv.v());
        if (std::holds_alternative<Uint::Db>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::Db>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      } else if (std::holds_alternative<Uint::Dc>(_sv.v())) {
        const auto &[x0] = std::get<Uint::Dc>(_sv.v());
        if (std::holds_alternative<Uint::Dc>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::Dc>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      } else if (std::holds_alternative<Uint::Dd>(_sv.v())) {
        const auto &[x0] = std::get<Uint::Dd>(_sv.v());
        if (std::holds_alternative<Uint::Dd>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::Dd>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      } else if (std::holds_alternative<Uint::De>(_sv.v())) {
        const auto &[x0] = std::get<Uint::De>(_sv.v());
        if (std::holds_alternative<Uint::De>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::De>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      } else {
        const auto &[x0] = std::get<Uint::Df>(_sv.v());
        if (std::holds_alternative<Uint::Df>(cur_y->v())) {
          const auto &[x1] = std::get<Uint::Df>(cur_y->v());
          cur = x0.get();
          cur_y = x1.get();
        } else {
          return false;
        }
      }
    }
  }

  bool uint_eq_dec(const Uint &y) const {
    bool h;
    bool b = this->uint_beq(y);
    if (b) {
      h = true;
    } else {
      h = false;
    }
    if (h) {
      return true;
    }
    return false;
  }

  uint64_t nb_digits() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const Uint *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Uint::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else if (std::holds_alternative<Uint::D0>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D0>(_sv.v());
        ++_pending;
        cur = d0.get();
      } else if (std::holds_alternative<Uint::D1>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D1>(_sv.v());
        ++_pending;
        cur = d0.get();
      } else if (std::holds_alternative<Uint::D2>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D2>(_sv.v());
        ++_pending;
        cur = d0.get();
      } else if (std::holds_alternative<Uint::D3>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D3>(_sv.v());
        ++_pending;
        cur = d0.get();
      } else if (std::holds_alternative<Uint::D4>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D4>(_sv.v());
        ++_pending;
        cur = d0.get();
      } else if (std::holds_alternative<Uint::D5>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D5>(_sv.v());
        ++_pending;
        cur = d0.get();
      } else if (std::holds_alternative<Uint::D6>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D6>(_sv.v());
        ++_pending;
        cur = d0.get();
      } else if (std::holds_alternative<Uint::D7>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D7>(_sv.v());
        ++_pending;
        cur = d0.get();
      } else if (std::holds_alternative<Uint::D8>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D8>(_sv.v());
        ++_pending;
        cur = d0.get();
      } else if (std::holds_alternative<Uint::D9>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D9>(_sv.v());
        ++_pending;
        cur = d0.get();
      } else if (std::holds_alternative<Uint::Da>(_sv.v())) {
        const auto &[d0] = std::get<Uint::Da>(_sv.v());
        ++_pending;
        cur = d0.get();
      } else if (std::holds_alternative<Uint::Db>(_sv.v())) {
        const auto &[d0] = std::get<Uint::Db>(_sv.v());
        ++_pending;
        cur = d0.get();
      } else if (std::holds_alternative<Uint::Dc>(_sv.v())) {
        const auto &[d0] = std::get<Uint::Dc>(_sv.v());
        ++_pending;
        cur = d0.get();
      } else if (std::holds_alternative<Uint::Dd>(_sv.v())) {
        const auto &[d0] = std::get<Uint::Dd>(_sv.v());
        ++_pending;
        cur = d0.get();
      } else if (std::holds_alternative<Uint::De>(_sv.v())) {
        const auto &[d0] = std::get<Uint::De>(_sv.v());
        ++_pending;
        cur = d0.get();
      } else {
        const auto &[d0] = std::get<Uint::Df>(_sv.v());
        ++_pending;
        cur = d0.get();
      }
    }
  }

  /// nzhead removes all head zero digits
  Uint nzhead() const {
    // Tail recursion as a loop.
    const Uint *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Uint::D0>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D0>(_sv.v());
        cur = d0.get();
      } else {
        return *cur;
      }
    }
  }

  /// unorm : normalization of unsigned integers
  Uint unorm() const {
    auto &&_sv = this->nzhead();
    if (std::holds_alternative<Uint::Nil>(_sv.v())) {
      return Uint::d0(Uint::nil());
    } else if (std::holds_alternative<Uint::D0>(_sv.v())) {
      const auto &[u] = std::get<Uint::D0>(_sv.v());
      return Uint::d0(crane::shared_child(u));
    } else if (std::holds_alternative<Uint::D1>(_sv.v())) {
      const auto &[u] = std::get<Uint::D1>(_sv.v());
      return Uint::d1(crane::shared_child(u));
    } else if (std::holds_alternative<Uint::D2>(_sv.v())) {
      const auto &[u] = std::get<Uint::D2>(_sv.v());
      return Uint::d2(crane::shared_child(u));
    } else if (std::holds_alternative<Uint::D3>(_sv.v())) {
      const auto &[u] = std::get<Uint::D3>(_sv.v());
      return Uint::d3(crane::shared_child(u));
    } else if (std::holds_alternative<Uint::D4>(_sv.v())) {
      const auto &[u] = std::get<Uint::D4>(_sv.v());
      return Uint::d4(crane::shared_child(u));
    } else if (std::holds_alternative<Uint::D5>(_sv.v())) {
      const auto &[u] = std::get<Uint::D5>(_sv.v());
      return Uint::d5(crane::shared_child(u));
    } else if (std::holds_alternative<Uint::D6>(_sv.v())) {
      const auto &[u] = std::get<Uint::D6>(_sv.v());
      return Uint::d6(crane::shared_child(u));
    } else if (std::holds_alternative<Uint::D7>(_sv.v())) {
      const auto &[u] = std::get<Uint::D7>(_sv.v());
      return Uint::d7(crane::shared_child(u));
    } else if (std::holds_alternative<Uint::D8>(_sv.v())) {
      const auto &[u] = std::get<Uint::D8>(_sv.v());
      return Uint::d8(crane::shared_child(u));
    } else if (std::holds_alternative<Uint::D9>(_sv.v())) {
      const auto &[u] = std::get<Uint::D9>(_sv.v());
      return Uint::d9(crane::shared_child(u));
    } else if (std::holds_alternative<Uint::Da>(_sv.v())) {
      const auto &[u] = std::get<Uint::Da>(_sv.v());
      return Uint::da(crane::shared_child(u));
    } else if (std::holds_alternative<Uint::Db>(_sv.v())) {
      const auto &[u] = std::get<Uint::Db>(_sv.v());
      return Uint::db(crane::shared_child(u));
    } else if (std::holds_alternative<Uint::Dc>(_sv.v())) {
      const auto &[u] = std::get<Uint::Dc>(_sv.v());
      return Uint::dc(crane::shared_child(u));
    } else if (std::holds_alternative<Uint::Dd>(_sv.v())) {
      const auto &[u] = std::get<Uint::Dd>(_sv.v());
      return Uint::dd(crane::shared_child(u));
    } else if (std::holds_alternative<Uint::De>(_sv.v())) {
      const auto &[u] = std::get<Uint::De>(_sv.v());
      return Uint::de(crane::shared_child(u));
    } else {
      const auto &[u] = std::get<Uint::Df>(_sv.v());
      return Uint::df(crane::shared_child(u));
    }
  }

  /// For conversions with binary numbers, it is easier to operate on
  /// little-endian numbers.
  Uint revapp(Uint d_) const {
    // Tail recursion as a loop.
    const Uint *cur = this;
    Uint cur_d_ = std::move(d_);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Uint::Nil>(_sv.v())) {
        return cur_d_;
      } else if (std::holds_alternative<Uint::D0>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D0>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::d0(std::move(cur_d_));
      } else if (std::holds_alternative<Uint::D1>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D1>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::d1(std::move(cur_d_));
      } else if (std::holds_alternative<Uint::D2>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D2>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::d2(std::move(cur_d_));
      } else if (std::holds_alternative<Uint::D3>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D3>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::d3(std::move(cur_d_));
      } else if (std::holds_alternative<Uint::D4>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D4>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::d4(std::move(cur_d_));
      } else if (std::holds_alternative<Uint::D5>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D5>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::d5(std::move(cur_d_));
      } else if (std::holds_alternative<Uint::D6>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D6>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::d6(std::move(cur_d_));
      } else if (std::holds_alternative<Uint::D7>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D7>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::d7(std::move(cur_d_));
      } else if (std::holds_alternative<Uint::D8>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D8>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::d8(std::move(cur_d_));
      } else if (std::holds_alternative<Uint::D9>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D9>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::d9(std::move(cur_d_));
      } else if (std::holds_alternative<Uint::Da>(_sv.v())) {
        const auto &[d0] = std::get<Uint::Da>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::da(std::move(cur_d_));
      } else if (std::holds_alternative<Uint::Db>(_sv.v())) {
        const auto &[d0] = std::get<Uint::Db>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::db(std::move(cur_d_));
      } else if (std::holds_alternative<Uint::Dc>(_sv.v())) {
        const auto &[d0] = std::get<Uint::Dc>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::dc(std::move(cur_d_));
      } else if (std::holds_alternative<Uint::Dd>(_sv.v())) {
        const auto &[d0] = std::get<Uint::Dd>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::dd(std::move(cur_d_));
      } else if (std::holds_alternative<Uint::De>(_sv.v())) {
        const auto &[d0] = std::get<Uint::De>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::de(std::move(cur_d_));
      } else {
        const auto &[d0] = std::get<Uint::Df>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::df(std::move(cur_d_));
      }
    }
  }

  Uint rev() const { return this->revapp(Uint::nil()); }

  Uint app(Uint d_) const { return this->rev().revapp(std::move(d_)); }

  /// nztail removes all trailing zero digits and return both the result and the
  /// number of removed digits.
  std::pair<Uint, uint64_t> nztail() const {
    auto aux_impl =
        [](auto &_self_aux, const Uint &d_rev) -> std::pair<Uint, uint64_t> {
          if (std::holds_alternative<Uint::D0>(d_rev.v())) {
            const auto &[d_rev0] = std::get<Uint::D0>(d_rev.v());
            auto [r, n] = _self_aux(_self_aux, *d_rev0);
            return std::make_pair(std::move(r), n + 1);
          } else {
            return std::make_pair(d_rev, UINT64_C(0));
          }
        };
    auto aux = [&](const Uint &d_rev) -> std::pair<Uint, uint64_t> {
      return aux_impl(aux_impl, d_rev);
    };
    auto [r, n] = aux(this->rev());
    return std::make_pair(r.rev(), n);
  }

  /// `del_head n d` removes @p n digits at beginning of `d` or returns `zero`
  /// if `d` has less than @p n digits.
  Uint del_head(uint64_t n) const {
    // Tail recursion as a loop.
    const Uint *cur = this;
    while (n != 0) {
      uint64_t n0 = n - 1;
      auto &&_sv = *cur;
      if (std::holds_alternative<Uint::Nil>(_sv.v())) {
        return Uint::d0(Uint::nil());
      } else if (std::holds_alternative<Uint::D0>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D0>(_sv.v());
        cur = d0.get();
        n = n0;
      } else if (std::holds_alternative<Uint::D1>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D1>(_sv.v());
        cur = d0.get();
        n = n0;
      } else if (std::holds_alternative<Uint::D2>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D2>(_sv.v());
        cur = d0.get();
        n = n0;
      } else if (std::holds_alternative<Uint::D3>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D3>(_sv.v());
        cur = d0.get();
        n = n0;
      } else if (std::holds_alternative<Uint::D4>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D4>(_sv.v());
        cur = d0.get();
        n = n0;
      } else if (std::holds_alternative<Uint::D5>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D5>(_sv.v());
        cur = d0.get();
        n = n0;
      } else if (std::holds_alternative<Uint::D6>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D6>(_sv.v());
        cur = d0.get();
        n = n0;
      } else if (std::holds_alternative<Uint::D7>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D7>(_sv.v());
        cur = d0.get();
        n = n0;
      } else if (std::holds_alternative<Uint::D8>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D8>(_sv.v());
        cur = d0.get();
        n = n0;
      } else if (std::holds_alternative<Uint::D9>(_sv.v())) {
        const auto &[d0] = std::get<Uint::D9>(_sv.v());
        cur = d0.get();
        n = n0;
      } else if (std::holds_alternative<Uint::Da>(_sv.v())) {
        const auto &[d0] = std::get<Uint::Da>(_sv.v());
        cur = d0.get();
        n = n0;
      } else if (std::holds_alternative<Uint::Db>(_sv.v())) {
        const auto &[d0] = std::get<Uint::Db>(_sv.v());
        cur = d0.get();
        n = n0;
      } else if (std::holds_alternative<Uint::Dc>(_sv.v())) {
        const auto &[d0] = std::get<Uint::Dc>(_sv.v());
        cur = d0.get();
        n = n0;
      } else if (std::holds_alternative<Uint::Dd>(_sv.v())) {
        const auto &[d0] = std::get<Uint::Dd>(_sv.v());
        cur = d0.get();
        n = n0;
      } else if (std::holds_alternative<Uint::De>(_sv.v())) {
        const auto &[d0] = std::get<Uint::De>(_sv.v());
        cur = d0.get();
        n = n0;
      } else {
        const auto &[d0] = std::get<Uint::Df>(_sv.v());
        cur = d0.get();
        n = n0;
      }
    }
    return *cur;
  }

  /// `del_tail n d` removes @p n digits at end of `d` or returns `zero` if `d`
  /// has less than @p n digits.
  Uint del_tail(uint64_t n) const { return this->rev().del_head(n).rev(); }
};

/// For signed integers, we use two constructors `Pos` and `Neg`.
struct Signed_int {
  // TYPES
  struct Pos {
    Uint d;
  };

  struct Neg {
    Uint d;
  };

  using variant_t = std::variant<Pos, Neg>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Signed_int() {}

  explicit Signed_int(Pos _v) : v_(std::move(_v)) {}

  explicit Signed_int(Neg _v) : v_(std::move(_v)) {}

  static Signed_int pos(Uint d) { return Signed_int(Pos{std::move(d)}); }

  static Signed_int neg(Uint d) { return Signed_int(Neg{std::move(d)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  bool signed_int_beq(const Signed_int &y) const {
    if (std::holds_alternative<Signed_int::Pos>(this->v())) {
      const auto &[d] = std::get<Signed_int::Pos>(this->v());
      if (std::holds_alternative<Signed_int::Pos>(y.v())) {
        const auto &[d0] = std::get<Signed_int::Pos>(y.v());
        return d.uint_beq(d0);
      } else {
        return false;
      }
    } else {
      const auto &[d] = std::get<Signed_int::Neg>(this->v());
      if (std::holds_alternative<Signed_int::Pos>(y.v())) {
        return false;
      } else {
        const auto &[d0] = std::get<Signed_int::Neg>(y.v());
        return d.uint_beq(d0);
      }
    }
  }

  bool signed_int_eq_dec(const Signed_int &y) const {
    bool h;
    bool b = this->signed_int_beq(y);
    if (b) {
      h = true;
    } else {
      h = false;
    }
    if (h) {
      return true;
    }
    return false;
  }

  /// norm : normalization of signed integers
  Signed_int norm() const {
    if (std::holds_alternative<Signed_int::Pos>(this->v())) {
      const auto &[d0] = std::get<Signed_int::Pos>(this->v());
      return Signed_int::pos(d0.unorm());
    } else {
      const auto &[d0] = std::get<Signed_int::Neg>(this->v());
      auto &&_sv0 = d0.nzhead();
      if (std::holds_alternative<Uint::Nil>(_sv0.v())) {
        return Signed_int::pos(Uint::d0(Uint::nil()));
      } else if (std::holds_alternative<Uint::D0>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D0>(_sv0.v());
        return Signed_int::neg(Uint::d0(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D1>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D1>(_sv0.v());
        return Signed_int::neg(Uint::d1(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D2>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D2>(_sv0.v());
        return Signed_int::neg(Uint::d2(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D3>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D3>(_sv0.v());
        return Signed_int::neg(Uint::d3(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D4>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D4>(_sv0.v());
        return Signed_int::neg(Uint::d4(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D5>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D5>(_sv0.v());
        return Signed_int::neg(Uint::d5(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D6>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D6>(_sv0.v());
        return Signed_int::neg(Uint::d6(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D7>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D7>(_sv0.v());
        return Signed_int::neg(Uint::d7(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D8>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D8>(_sv0.v());
        return Signed_int::neg(Uint::d8(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D9>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D9>(_sv0.v());
        return Signed_int::neg(Uint::d9(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::Da>(_sv0.v())) {
        const auto &[u] = std::get<Uint::Da>(_sv0.v());
        return Signed_int::neg(Uint::da(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::Db>(_sv0.v())) {
        const auto &[u] = std::get<Uint::Db>(_sv0.v());
        return Signed_int::neg(Uint::db(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::Dc>(_sv0.v())) {
        const auto &[u] = std::get<Uint::Dc>(_sv0.v());
        return Signed_int::neg(Uint::dc(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::Dd>(_sv0.v())) {
        const auto &[u] = std::get<Uint::Dd>(_sv0.v());
        return Signed_int::neg(Uint::dd(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::De>(_sv0.v())) {
        const auto &[u] = std::get<Uint::De>(_sv0.v());
        return Signed_int::neg(Uint::de(crane::shared_child(u)));
      } else {
        const auto &[u] = std::get<Uint::Df>(_sv0.v());
        return Signed_int::neg(Uint::df(crane::shared_child(u)));
      }
    }
  }

  /// A few easy operations. For more advanced computations, use the conversions
  /// with other Rocq numeral datatypes (e.g. Z) and the operations on them.
  Signed_int opp() const {
    if (std::holds_alternative<Signed_int::Pos>(this->v())) {
      const auto &[d0] = std::get<Signed_int::Pos>(this->v());
      return Signed_int::neg(d0);
    } else {
      const auto &[d0] = std::get<Signed_int::Neg>(this->v());
      return Signed_int::pos(d0);
    }
  }

  Uint abs() const {
    if (std::holds_alternative<Signed_int::Pos>(this->v())) {
      const auto &[d0] = std::get<Signed_int::Pos>(this->v());
      return d0;
    } else {
      const auto &[d0] = std::get<Signed_int::Neg>(this->v());
      return d0;
    }
  }

  Signed_int app_int(Uint d2) const {
    if (std::holds_alternative<Signed_int::Pos>(this->v())) {
      const auto &[d3] = std::get<Signed_int::Pos>(this->v());
      return Signed_int::pos(d3.app(std::move(d2)));
    } else {
      const auto &[d3] = std::get<Signed_int::Neg>(this->v());
      return Signed_int::neg(d3.app(std::move(d2)));
    }
  }

  std::pair<Signed_int, uint64_t> nztail_int() const {
    if (std::holds_alternative<Signed_int::Pos>(this->v())) {
      const auto &[d0] = std::get<Signed_int::Pos>(this->v());
      auto [r, n] = d0.nztail();
      return std::make_pair(Signed_int::pos(std::move(r)), n);
    } else {
      const auto &[d0] = std::get<Signed_int::Neg>(this->v());
      auto [r, n] = d0.nztail();
      return std::make_pair(Signed_int::neg(std::move(r)), n);
    }
  }

  Uint del_head_int(uint64_t n) const {
    if (std::holds_alternative<Signed_int::Pos>(this->v())) {
      const auto &[d0] = std::get<Signed_int::Pos>(this->v());
      return d0.del_head(n);
    } else {
      const auto &[d0] = std::get<Signed_int::Neg>(this->v());
      return d0.del_head(n);
    }
  }

  Signed_int del_tail_int(uint64_t n) const {
    if (std::holds_alternative<Signed_int::Pos>(this->v())) {
      const auto &[d0] = std::get<Signed_int::Pos>(this->v());
      return Signed_int::pos(d0.del_tail(n));
    } else {
      const auto &[d0] = std::get<Signed_int::Neg>(this->v());
      return Signed_int::neg(d0.del_tail(n));
    }
  }
};

/// For decimal numbers, we use two constructors `Hexadecimal` and
/// `HexadecimalExp`, depending on whether or not they are given with an
/// exponent (e.g., 0x1.a2p+01). `i` is the integral part while `f` is the
/// fractional part (beware that leading zeroes do matter).
struct Hexadecimal {
  // TYPES
  struct Hexadecimal0 {
    Signed_int i;
    Uint f;
  };

  struct HexadecimalExp {
    Signed_int i;
    Uint f;
    Decimal::Signed_int e;
  };

  using variant_t = std::variant<Hexadecimal0, HexadecimalExp>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Hexadecimal() {}

  explicit Hexadecimal(Hexadecimal0 _v) : v_(std::move(_v)) {}

  explicit Hexadecimal(HexadecimalExp _v) : v_(std::move(_v)) {}

  static Hexadecimal hexadecimal0(Signed_int i, Uint f) {
    return Hexadecimal(Hexadecimal0{std::move(i), std::move(f)});
  }

  static Hexadecimal hexadecimalexp(Signed_int i, Uint f,
                                    Decimal::Signed_int e) {
    return Hexadecimal(HexadecimalExp{std::move(i), std::move(f),
                                      std::move(e)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  bool hexadecimal_beq(const Hexadecimal &y) const {
    if (std::holds_alternative<Hexadecimal::Hexadecimal0>(this->v())) {
      const auto &[i, f] = std::get<Hexadecimal::Hexadecimal0>(this->v());
      if (std::holds_alternative<Hexadecimal::Hexadecimal0>(y.v())) {
        const auto &[i0, f0] = std::get<Hexadecimal::Hexadecimal0>(y.v());
        return i.signed_int_beq(i0) && f.uint_beq(f0);
      } else {
        return false;
      }
    } else {
      const auto &[i, f, e] = std::get<Hexadecimal::HexadecimalExp>(this->v());
      if (std::holds_alternative<Hexadecimal::Hexadecimal0>(y.v())) {
        return false;
      } else {
        const auto &[i0, f0, e0] = std::get<Hexadecimal::HexadecimalExp>(y.v());
        return i.signed_int_beq(i0) && f.uint_beq(f0) && e.signed_int_beq(e0);
      }
    }
  }

  bool hexadecimal_eq_dec(const Hexadecimal &y) const {
    bool h;
    bool b = this->hexadecimal_beq(y);
    if (b) {
      h = true;
    } else {
      h = false;
    }
    if (h) {
      return true;
    }
    return false;
  }
};
} // namespace Hexadecimal
