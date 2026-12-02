#pragma once
/// @file
/// `Decimal.uint` is emitted as `struct Uint {};` -- an inductive with all of
/// its constructors dropped -- and every use of it then fails:
///
/// {v struct Uint {}; unknown type name 'Uint' no viable conversion from
/// 'std::string' to 'String' v}

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct Uint;

struct Little {
  /// Successor of little-endian numbers
  static Uint succ(const Uint &d);
};

struct String;

/// Decimal/String conversion where `Nil` is `""`
struct NilEmpty {
  static String string_of_uint(const Uint &d);
};

/// Decimal/String conversions where `Nil` is `"0"`
struct NilZero {
  static String string_of_uint(const Uint &d);
};

/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool_ { TRUE_, FALSE_ };

struct Nat {
  /// nat is the datatype of natural numbers built from `O` and successor `S`;
  /// note that the constructor name is the letter O. Numbers in nat can be
  /// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`
  struct nat {
    // TYPES
    struct O {};

    struct S {
      std::shared_ptr<Nat::nat> a0;
    };

    using variant_t = std::variant<O, S>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    nat() {}

    explicit nat(O _v) : v_(_v) {}

    explicit nat(S _v) : v_(std::move(_v)) {}

    static Nat::nat o() { return Nat::nat(O{}); }

    static Nat::nat s(crane::shared_child_slot<Nat::nat> a0) {
      return Nat::nat(S{a0.take()});
    }

    // MANIPULATORS
    ~nat() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat::nat> {
        if (auto *_alt = std::get_if<S>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a0);
          }
        }
        return nullptr;
      };
      std::shared_ptr<Nat::nat> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    nat(const nat &) = default;
    nat &operator=(const nat &) = default;
    nat(nat &&) = default;
    nat &operator=(nat &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  static Uint to_little_uint(const Nat::nat &n, Uint acc);
  static Uint to_uint(const Nat::nat &n);
};

/// Unsigned integers are just lists of digits. For instance, ten is (D1 (D0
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

  using variant_t = std::variant<Nil, D0, D1, D2, D3, D4, D5, D6, D7, D8, D9>;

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
      } else {
        const auto &[d0] = std::get<Uint::D9>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint::d9(std::move(cur_d_));
      }
    }
  }

  Uint rev() const { return this->revapp(Uint::nil()); }
};

/// Definition of ascii character as a 8 bits constructor
struct Ascii {
  // DATA
  Bool_ a0;
  Bool_ a1;
  Bool_ a2;
  Bool_ a3;
  Bool_ a4;
  Bool_ a5;
  Bool_ a6;
  Bool_ a7;

  // ACCESSORS
  Ascii clone() const { return {a0, a1, a2, a3, a4, a5, a6, a7}; }

  // CREATORS
  static Ascii ascii0(Bool_ a0, Bool_ a1, Bool_ a2, Bool_ a3, Bool_ a4,
                      Bool_ a5, Bool_ a6, Bool_ a7) {
    return {a0, a1, a2, a3, a4, a5, a6, a7};
  }
};

/// Implementation of string as list of ascii characters
struct String {
  // TYPES
  struct EmptyString {};

  struct String0 {
    Ascii a0;
    std::shared_ptr<String> a1;
  };

  using variant_t = std::variant<EmptyString, String0>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  String() {}

  explicit String(EmptyString _v) : v_(_v) {}

  explicit String(String0 _v) : v_(std::move(_v)) {}

  static String emptystring() { return String(EmptyString{}); }

  static String string0(Ascii a0, crane::shared_child_slot<String> a1) {
    return String(String0{std::move(a0), a1.take()});
  }

  // MANIPULATORS
  ~String() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<String> {
      if (auto *_alt = std::get_if<String0>(&_v)) {
        if (_alt->a1 && _alt->a1.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a1);
        }
      }
      return nullptr;
    };
    std::shared_ptr<String> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  String(const String &) = default;
  String &operator=(const String &) = default;
  String(String &&) = default;
  String &operator=(String &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  /// Length
  Nat::nat length() const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat::nat> _root{};
    std::shared_ptr<Nat::nat> *_write = nullptr;
    const String *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<String::EmptyString>(_sv.v())) {
        auto _value = Nat::nat::o();
        (_write ? *(*_write = std::make_shared<Nat::nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[_, s_] = std::get<String::String0>(_sv.v());
        auto _cell = Nat::nat::S(nullptr);
        Nat::nat &_node =
            _write ? *(*_write = std::make_shared<Nat::nat>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<Nat::nat::S>(_node.v_mut()).a0;
        cur = s_.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct EmptyInductiveDecimalUint {
  static String s(const Nat::nat &n);
  static inline const Nat::nat test =
      s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::o()))))))))))))))))))))))))))))))))))))))))))).length();
};
