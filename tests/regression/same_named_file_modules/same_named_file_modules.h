#pragma once
/// @file
/// Crane bug: two modules of the same name, declared in different library
/// files, are emitted under the one name when one of them is an alias.
/// `OrderedTypeEx.Positive_as_OT` is a module of its own and
/// `OrdersEx.Positive_as_OT` an alias of `BinPos.Pos`. Using both, the clash is
/// noticed only halfway: some references are renamed to `Coq_Positive_as_OT`,
/// which is never declared, while the alias is still emitted under the struct's
/// name -- "typedef redefinition with different types ('Coq_Pos' vs
/// 'Positive_as_OT')", "unknown type name 'Coq_Positive_as_OT'". With
/// `Nat_as_OT` the same pair is "definition of type 'Nat_as_OT' conflicts with
/// type alias of the same name".

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

enum class Reflect;
struct Uint;

struct Little {
  /// Doubling little-endian numbers
  static Uint double_(const Uint &d);
  static Uint succ_double(const Uint &d);
};

struct Uint0;

struct Coq_Little {
  /// Doubling little-endian numbers
  static Uint0 double_(const Uint0 &d);
  static Uint0 succ_double(const Uint0 &d);
};

struct Bool {
  static Reflect iff_reflect(bool b);
};

enum class Reflect { REFLECTT, REFLECTF };

/// Polymorphic lists and some operations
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, A &, T1 &&>
  T1 fold_right(F0 &&f, T1 a0) const {
    const List<A> *_self = this;

    // Explicit stack for the non-tail recursion of fold_right.
    struct _call {
      const List<A> *_self;
    };

    struct _after_fold_right {
      A b;
    };

    using _frame = std::variant<_call, _after_fold_right>;
    T1 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
          _stack.emplace_back(_after_fold_right{b});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [b] = std::move(std::get<_after_fold_right>(_popped));
        _stack.pop_back();
        _result = f(b, std::move(_result));
      }
    }
    return _result;
  }

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }
};

enum class Comparison { EQ, LT, GT };
/// For having clean interfaces after extraction, CompareSpec is declared in
/// Prop. For some situations, it is nonetheless useful to have a version in
/// Type. Interestingly, these two versions are equivalent.
enum class CompareSpecT { COMPEQT, COMPLTT, COMPGTT };
template <typename A = void> using CompSpecT = CompareSpecT;

struct Datatypes {
  static CompareSpecT CompareSpec2Type(Comparison c);
  template <typename A>
  static CompSpecT<A> CompSpec2Type(const A &_x, const A &_x0, Comparison x);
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
};

/// Unsigned integers are just lists of digits. For instance, sixteen is (D1 (D0
/// Nil))
struct Uint0 {
  // TYPES
  struct Nil0 {};

  struct D10 {
    std::shared_ptr<Uint0> a0;
  };

  struct D11 {
    std::shared_ptr<Uint0> a0;
  };

  struct D12 {
    std::shared_ptr<Uint0> a0;
  };

  struct D13 {
    std::shared_ptr<Uint0> a0;
  };

  struct D14 {
    std::shared_ptr<Uint0> a0;
  };

  struct D15 {
    std::shared_ptr<Uint0> a0;
  };

  struct D16 {
    std::shared_ptr<Uint0> a0;
  };

  struct D17 {
    std::shared_ptr<Uint0> a0;
  };

  struct D18 {
    std::shared_ptr<Uint0> a0;
  };

  struct D19 {
    std::shared_ptr<Uint0> a0;
  };

  struct Da {
    std::shared_ptr<Uint0> a0;
  };

  struct Db {
    std::shared_ptr<Uint0> a0;
  };

  struct Dc {
    std::shared_ptr<Uint0> a0;
  };

  struct Dd {
    std::shared_ptr<Uint0> a0;
  };

  struct De {
    std::shared_ptr<Uint0> a0;
  };

  struct Df {
    std::shared_ptr<Uint0> a0;
  };

  using variant_t = std::variant<Nil0, D10, D11, D12, D13, D14, D15, D16, D17,
                                 D18, D19, Da, Db, Dc, Dd, De, Df>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Uint0() {}

  explicit Uint0(Nil0 _v) : v_(_v) {}

  explicit Uint0(D10 _v) : v_(std::move(_v)) {}

  explicit Uint0(D11 _v) : v_(std::move(_v)) {}

  explicit Uint0(D12 _v) : v_(std::move(_v)) {}

  explicit Uint0(D13 _v) : v_(std::move(_v)) {}

  explicit Uint0(D14 _v) : v_(std::move(_v)) {}

  explicit Uint0(D15 _v) : v_(std::move(_v)) {}

  explicit Uint0(D16 _v) : v_(std::move(_v)) {}

  explicit Uint0(D17 _v) : v_(std::move(_v)) {}

  explicit Uint0(D18 _v) : v_(std::move(_v)) {}

  explicit Uint0(D19 _v) : v_(std::move(_v)) {}

  explicit Uint0(Da _v) : v_(std::move(_v)) {}

  explicit Uint0(Db _v) : v_(std::move(_v)) {}

  explicit Uint0(Dc _v) : v_(std::move(_v)) {}

  explicit Uint0(Dd _v) : v_(std::move(_v)) {}

  explicit Uint0(De _v) : v_(std::move(_v)) {}

  explicit Uint0(Df _v) : v_(std::move(_v)) {}

  static Uint0 nil0() { return Uint0(Nil0{}); }

  static Uint0 d10(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D10{a0.take()});
  }

  static Uint0 d11(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D11{a0.take()});
  }

  static Uint0 d12(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D12{a0.take()});
  }

  static Uint0 d13(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D13{a0.take()});
  }

  static Uint0 d14(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D14{a0.take()});
  }

  static Uint0 d15(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D15{a0.take()});
  }

  static Uint0 d16(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D16{a0.take()});
  }

  static Uint0 d17(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D17{a0.take()});
  }

  static Uint0 d18(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D18{a0.take()});
  }

  static Uint0 d19(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D19{a0.take()});
  }

  static Uint0 da(crane::shared_child_slot<Uint0> a0) {
    return Uint0(Da{a0.take()});
  }

  static Uint0 db(crane::shared_child_slot<Uint0> a0) {
    return Uint0(Db{a0.take()});
  }

  static Uint0 dc(crane::shared_child_slot<Uint0> a0) {
    return Uint0(Dc{a0.take()});
  }

  static Uint0 dd(crane::shared_child_slot<Uint0> a0) {
    return Uint0(Dd{a0.take()});
  }

  static Uint0 de(crane::shared_child_slot<Uint0> a0) {
    return Uint0(De{a0.take()});
  }

  static Uint0 df(crane::shared_child_slot<Uint0> a0) {
    return Uint0(Df{a0.take()});
  }

  // MANIPULATORS
  ~Uint0() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Uint0> {
      if (auto *_alt = std::get_if<D10>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D11>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D12>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D13>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D14>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D15>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D16>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D17>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D18>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D19>(&_v)) {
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
    std::shared_ptr<Uint0> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Uint0(const Uint0 &) = default;
  Uint0 &operator=(const Uint0 &) = default;
  Uint0(Uint0 &&) = default;
  Uint0 &operator=(Uint0 &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  /// For conversions with binary numbers, it is easier to operate on
  /// little-endian numbers.
  Uint0 revapp0(Uint0 d_) const {
    // Tail recursion as a loop.
    const Uint0 *cur = this;
    Uint0 cur_d_ = std::move(d_);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Uint0::Nil0>(_sv.v())) {
        return cur_d_;
      } else if (std::holds_alternative<Uint0::D10>(_sv.v())) {
        const auto &[d0] = std::get<Uint0::D10>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::d10(std::move(cur_d_));
      } else if (std::holds_alternative<Uint0::D11>(_sv.v())) {
        const auto &[d0] = std::get<Uint0::D11>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::d11(std::move(cur_d_));
      } else if (std::holds_alternative<Uint0::D12>(_sv.v())) {
        const auto &[d0] = std::get<Uint0::D12>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::d12(std::move(cur_d_));
      } else if (std::holds_alternative<Uint0::D13>(_sv.v())) {
        const auto &[d0] = std::get<Uint0::D13>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::d13(std::move(cur_d_));
      } else if (std::holds_alternative<Uint0::D14>(_sv.v())) {
        const auto &[d0] = std::get<Uint0::D14>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::d14(std::move(cur_d_));
      } else if (std::holds_alternative<Uint0::D15>(_sv.v())) {
        const auto &[d0] = std::get<Uint0::D15>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::d15(std::move(cur_d_));
      } else if (std::holds_alternative<Uint0::D16>(_sv.v())) {
        const auto &[d0] = std::get<Uint0::D16>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::d16(std::move(cur_d_));
      } else if (std::holds_alternative<Uint0::D17>(_sv.v())) {
        const auto &[d0] = std::get<Uint0::D17>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::d17(std::move(cur_d_));
      } else if (std::holds_alternative<Uint0::D18>(_sv.v())) {
        const auto &[d0] = std::get<Uint0::D18>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::d18(std::move(cur_d_));
      } else if (std::holds_alternative<Uint0::D19>(_sv.v())) {
        const auto &[d0] = std::get<Uint0::D19>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::d19(std::move(cur_d_));
      } else if (std::holds_alternative<Uint0::Da>(_sv.v())) {
        const auto &[d0] = std::get<Uint0::Da>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::da(std::move(cur_d_));
      } else if (std::holds_alternative<Uint0::Db>(_sv.v())) {
        const auto &[d0] = std::get<Uint0::Db>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::db(std::move(cur_d_));
      } else if (std::holds_alternative<Uint0::Dc>(_sv.v())) {
        const auto &[d0] = std::get<Uint0::Dc>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::dc(std::move(cur_d_));
      } else if (std::holds_alternative<Uint0::Dd>(_sv.v())) {
        const auto &[d0] = std::get<Uint0::Dd>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::dd(std::move(cur_d_));
      } else if (std::holds_alternative<Uint0::De>(_sv.v())) {
        const auto &[d0] = std::get<Uint0::De>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::de(std::move(cur_d_));
      } else {
        const auto &[d0] = std::get<Uint0::Df>(_sv.v());
        cur = d0.get();
        cur_d_ = Uint0::df(std::move(cur_d_));
      }
    }
  }

  Uint0 rev0() const { return this->revapp0(Uint0::nil0()); }
};

/// For signed integers, we use two constructors `Pos` and `Neg`.
struct Signed_int0 {
  // TYPES
  struct Pos0 {
    Uint0 d;
  };

  struct Neg0 {
    Uint0 d;
  };

  using variant_t = std::variant<Pos0, Neg0>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Signed_int0() {}

  explicit Signed_int0(Pos0 _v) : v_(std::move(_v)) {}

  explicit Signed_int0(Neg0 _v) : v_(std::move(_v)) {}

  static Signed_int0 pos0(Uint0 d) { return Signed_int0(Pos0{std::move(d)}); }

  static Signed_int0 neg0(Uint0 d) { return Signed_int0(Neg0{std::move(d)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Positive;
struct N;
struct Uint1;
struct Signed_int1;
template <typename X> struct Compare;
template <typename M>
concept EqLtLe = requires {
  typename M::t;
};

/// positive is a datatype representing the strictly positive integers in a
/// binary way. Starting from 1 (represented by `xH`), one can add a new least
/// significant digit via `xO` (digit 0) or `xI` (digit 1). Numbers in positive
/// will also be denoted using a decimal notation; e.g. `6%positive` will
/// abbreviate `xO (xI xH)`
struct Positive {
  // TYPES
  struct XI {
    std::shared_ptr<Positive> a0;
  };

  struct XO {
    std::shared_ptr<Positive> a0;
  };

  struct XH {};

  using variant_t = std::variant<XI, XO, XH>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Positive() {}

  explicit Positive(XI _v) : v_(std::move(_v)) {}

  explicit Positive(XO _v) : v_(std::move(_v)) {}

  explicit Positive(XH _v) : v_(_v) {}

  static Positive xi(crane::shared_child_slot<Positive> a0) {
    return Positive(XI{a0.take()});
  }

  static Positive xo(crane::shared_child_slot<Positive> a0) {
    return Positive(XO{a0.take()});
  }

  static Positive xh() { return Positive(XH{}); }

  // MANIPULATORS
  ~Positive() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Positive> {
      if (auto *_alt = std::get_if<XI>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<XO>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Positive> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Positive(const Positive &) = default;
  Positive &operator=(const Positive &) = default;
  Positive(Positive &&) = default;
  Positive &operator=(Positive &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// N is a datatype representing natural numbers in a binary way, by extending
/// the positive datatype with a zero. Numbers in N will also be denoted using a
/// decimal notation; e.g. `6%N` will abbreviate `Npos (xO (xI xH))`
struct N {
  // TYPES
  struct N0 {};

  struct Npos {
    Positive a0;
  };

  using variant_t = std::variant<N0, Npos>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  N() {}

  explicit N(N0 _v) : v_(_v) {}

  explicit N(Npos _v) : v_(std::move(_v)) {}

  static N n0() { return N(N0{}); }

  static N npos(Positive a0) { return N(Npos{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Uint1 {
  // TYPES
  struct UIntDecimal {
    Uint u;
  };

  struct UIntHexadecimal {
    Uint0 u;
  };

  using variant_t = std::variant<UIntDecimal, UIntHexadecimal>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Uint1() {}

  explicit Uint1(UIntDecimal _v) : v_(std::move(_v)) {}

  explicit Uint1(UIntHexadecimal _v) : v_(std::move(_v)) {}

  static Uint1 uintdecimal(Uint u) { return Uint1(UIntDecimal{std::move(u)}); }

  static Uint1 uinthexadecimal(Uint0 u) {
    return Uint1(UIntHexadecimal{std::move(u)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Signed_int1 {
  // TYPES
  struct IntDecimal {
    Signed_int i;
  };

  struct IntHexadecimal {
    Signed_int0 i;
  };

  using variant_t = std::variant<IntDecimal, IntHexadecimal>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Signed_int1() {}

  explicit Signed_int1(IntDecimal _v) : v_(std::move(_v)) {}

  explicit Signed_int1(IntHexadecimal _v) : v_(std::move(_v)) {}

  static Signed_int1 intdecimal(Signed_int i) {
    return Signed_int1(IntDecimal{std::move(i)});
  }

  static Signed_int1 inthexadecimal(Signed_int0 i) {
    return Signed_int1(IntHexadecimal{std::move(i)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

template <EqLtLe O, typename P> struct MakeOrderTac {};

struct Pos {
  struct mask {
    // TYPES
    struct IsNul {};

    struct IsPos {
      Positive a0;
    };

    struct IsNeg {};

    using variant_t = std::variant<IsNul, IsPos, IsNeg>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mask() {}

    explicit mask(IsNul _v) : v_(_v) {}

    explicit mask(IsPos _v) : v_(std::move(_v)) {}

    explicit mask(IsNeg _v) : v_(_v) {}

    static mask isnul() { return mask(IsNul{}); }

    static mask ispos(Positive a0) { return mask(IsPos{std::move(a0)}); }

    static mask isneg() { return mask(IsNeg{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };
};

template <typename X> struct Compare {
  // TYPES
  struct LT {};

  struct EQ {};

  struct GT {};

  using variant_t = std::variant<LT, EQ, GT>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Compare() {}

  explicit Compare(LT _v) : v_(_v) {}

  explicit Compare(EQ _v) : v_(_v) {}

  explicit Compare(GT _v) : v_(_v) {}

  static Compare<X> lt() { return Compare<X>(LT{}); }

  static Compare<X> eq() { return Compare<X>(EQ{}); }

  static Compare<X> gt() { return Compare<X>(GT{}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

template <typename M>
concept OrderedType = requires {
  typename M::t;
  {
    M::compare(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<Compare<typename M::t>>;
  {
    M::eq_dec(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<bool>;
};

/// Additional properties that can be derived from signature `OrderedType`.
template <OrderedType O> struct OrderedTypeFacts {
  struct TO {
    using t = typename O::t;
  };

  struct IsTO {};

  using OrderTac = MakeOrderTac<TO, IsTO>;

  /// For compatibility reasons
  static bool eq_dec(typename O::t x, typename O::t x0) {
    return O::eq_dec(std::move(x), std::move(x0));
  }

  static bool lt_dec(typename O::t x, typename O::t y) {
    auto &&_sv = O::compare(std::move(x), std::move(y));
    if (std::holds_alternative<typename Compare<typename O::t>::LT>(_sv.v())) {
      return true;
    } else {
      return false;
    }
  }

  static bool eqb(typename O::t x, typename O::t y) {
    if (eq_dec(std::move(x), std::move(y))) {
      return true;
    }
    return false;
  }
};

template <OrderedType O> struct KeyOrderedType {
  using MO = OrderedTypeFacts<O>;
};

/// Every definitions and early properties about positive numbers are placed in
/// a module `Pos` for qualification purpose.
struct Coq_Pos {
  static Positive succ(const Positive &x);
  static Positive add(const Positive &x, const Positive &y);
  static Positive add_carry(const Positive &x, const Positive &y);
  static Positive pred_double(const Positive &x);
  static N pred_N(const Positive &x);

  struct mask {
    // TYPES
    struct IsNul {};

    struct IsPos {
      Positive a0;
    };

    struct IsNeg {};

    using variant_t = std::variant<IsNul, IsPos, IsNeg>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mask() {}

    explicit mask(IsNul _v) : v_(_v) {}

    explicit mask(IsPos _v) : v_(std::move(_v)) {}

    explicit mask(IsNeg _v) : v_(_v) {}

    static mask isnul() { return mask(IsNul{}); }

    static mask ispos(Positive a0) { return mask(IsPos{std::move(a0)}); }

    static mask isneg() { return mask(IsNeg{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// Relation between Pos::compare and Pos::sub_mask
    Comparison mask2cmp() const {
      if (std::holds_alternative<mask::IsNul>(this->v())) {
        return Comparison::EQ;
      } else if (std::holds_alternative<mask::IsPos>(this->v())) {
        return Comparison::GT;
      } else {
        return Comparison::LT;
      }
    }

    mask pred_mask() const {
      if (std::holds_alternative<mask::IsPos>(this->v())) {
        const auto &[q] = std::get<mask::IsPos>(this->v());
        if (std::holds_alternative<Positive::XH>(q.v())) {
          return mask::isnul();
        } else {
          return mask::ispos(pred(q));
        }
      } else {
        return mask::isneg();
      }
    }

    mask double_mask() const {
      if (std::holds_alternative<mask::IsNul>(this->v())) {
        return mask::isnul();
      } else if (std::holds_alternative<mask::IsPos>(this->v())) {
        const auto &[p] = std::get<mask::IsPos>(this->v());
        return mask::ispos(Positive::xo(p));
      } else {
        return mask::isneg();
      }
    }

    mask succ_double_mask() const {
      if (std::holds_alternative<mask::IsNul>(this->v())) {
        return mask::ispos(Positive::xh());
      } else if (std::holds_alternative<mask::IsPos>(this->v())) {
        const auto &[p] = std::get<mask::IsPos>(this->v());
        return mask::ispos(Positive::xi(p));
      } else {
        return mask::isneg();
      }
    }

    template <typename P, typename F1> P mask_rec(P f, F1 &&f0, P f1) const {
      return this->template mask_rect<P>(std::move(f), f0, std::move(f1));
    }

    template <typename P, typename F1>
      requires std::is_invocable_r_v<P, F1 &, const Positive &>
    P mask_rect(P f, F1 &&f0, P f1) const {
      if (std::holds_alternative<mask::IsNul>(this->v())) {
        return f;
      } else if (std::holds_alternative<mask::IsPos>(this->v())) {
        const auto &[p] = std::get<mask::IsPos>(this->v());
        return f0(p);
      } else {
        return f1;
      }
    }
  };

  static mask double_pred_mask(const Positive &x);
  static mask sub_mask(const Positive &x, const Positive &y);
  static mask sub_mask_carry(const Positive &x, const Positive &y);
  static Positive sub(const Positive &x, const Positive &y);
  static Positive mul(const Positive &x, Positive y);

  template <typename A, typename F0>
    requires std::is_invocable_r_v<A, F0 &, A> &&
             std::is_invocable_r_v<A, F0 &, const A &>
  static A iter(F0 &&f, const A &x, const Positive &n) {
    if (std::holds_alternative<Positive::XI>(n.v())) {
      const auto &[n_] = std::get<Positive::XI>(n.v());
      return f(iter<A>(f, iter<A>(f, x, *n_), *n_));
    } else if (std::holds_alternative<Positive::XO>(n.v())) {
      const auto &[n_] = std::get<Positive::XO>(n.v());
      return iter<A>(f, iter<A>(f, x, *n_), *n_);
    } else {
      return f(x);
    }
  }

  static Positive div2(const Positive &p);
  /// Division by 2 rounded up
  static Positive div2_up(const Positive &p);
  static Comparison compare_cont(Comparison r, const Positive &x,
                                 const Positive &y);
  static Comparison compare(const Positive &x, const Positive &y);
  static bool eqb(const Positive &p, const Positive &q);
  static bool leb(const Positive &x, const Positive &y);

  /// We proceed by blocks of two digits : if p is written qbb' then sqrt(p)
  /// will be sqrt(q)~0 or sqrt(q)~1. For deciding easily in which case we are,
  /// we store the remainder (as a mask, since it can be null). Instead of
  /// copy-pasting the following code four times, we factorize as an auxiliary
  /// function, with f and g being either xO or xI depending of the initial
  /// digits. NB: (sub_mask (g (f 1)) 4) is a hack, morally it's g (f 0).
  template <typename F0, typename F1>
  static std::pair<Positive, mask> sqrtrem_step(F0 &&f, F1 &&g,
                                                std::pair<Positive, mask> p) {
    auto [s, y] = std::move(p);
    if (std::holds_alternative<mask::IsPos>(y.v_mut())) {
      auto &[r] = std::get<mask::IsPos>(y.v_mut());
      Positive s_ = Positive::xi(Positive::xo(s));
      Positive r_ = g(f(std::move(r)));
      return leb(s_, r_)
          ? std::make_pair(Positive::xi(std::move(s)), sub_mask(r_, s_))
          : std::make_pair(Positive::xo(std::move(s)),
                           mask::ispos(std::move(r_)));
    } else {
      return std::make_pair(
          Positive::xo(std::move(s)),
          sub_mask(g(f(Positive::xh())),
                   Positive::xo(Positive::xo(Positive::xh()))));
    }
  }

  static std::pair<Positive, mask> sqrtrem(const Positive &p);
  static Positive sqrt(const Positive &p);
  static N Nsucc_double(const N &x);
  static N Ndouble(const N &n);
  /// Logical `or`
  static Positive lor(const Positive &p, const Positive &q);
  /// Logical `and`
  static N land(const Positive &p, const Positive &q);
  /// Logical `diff`
  static N ldiff(const Positive &p, const Positive &q);
  /// `xor`
  static N lxor(const Positive &p, const Positive &q);

  template <typename A, typename F0>
    requires std::is_invocable_r_v<A, F0 &, A &, A> &&
             std::is_invocable_r_v<A, F0 &, A &, A &>
  static A iter_op(F0 &&op, const Positive &p, A a) {
    if (std::holds_alternative<Positive::XI>(p.v())) {
      const auto &[p0] = std::get<Positive::XI>(p.v());
      return op(a, iter_op<A>(op, *p0, op(a, a)));
    } else if (std::holds_alternative<Positive::XO>(p.v())) {
      const auto &[p0] = std::get<Positive::XO>(p.v());
      return iter_op<A>(op, *p0, op(a, a));
    } else {
      return a;
    }
  }

  static uint64_t to_nat(const Positive &x);
  static Positive of_succ_nat(uint64_t n);
  using t = Positive;
  static Positive pred(const Positive &x);
  static Positive pow(const Positive &x, const Positive &x0);
  static Positive square(const Positive &p);
  static uint64_t size_nat(const Positive &p);
  /// Same, with positive output
  static Positive size(const Positive &p);
  static Positive min(Positive p, Positive p_);
  static Positive max(Positive p, Positive p_);
  static bool ltb(const Positive &x, const Positive &y);
  /// Instead of the Euclid algorithm, we use here the Stein binary algorithm,
  /// which is faster for this representation. This algorithm is almost
  /// structural, but in the last cases we do some recursive calls on
  /// subtraction, hence the need for a counter.
  static Positive gcdn(uint64_t n, const Positive &a, const Positive &b);
  /// We'll show later that we need at most (log2(a.b)) loops
  static Positive gcd(const Positive &a, const Positive &b);
  static std::pair<Positive, std::pair<Positive, Positive>>
  ggcdn(uint64_t n, const Positive &a, const Positive &b);
  static std::pair<Positive, std::pair<Positive, Positive>>
  ggcd(const Positive &a, const Positive &b);
  /// Shifts. NB: right shift of 1 stays at 1.
  static Positive shiftl_nat(Positive p, uint64_t n);
  static Positive shiftr_nat(Positive p, uint64_t n);
  static Positive shiftl(Positive p, const N &n);
  static Positive shiftr(Positive p, const N &n);
  /// Checking whether a particular bit is set or not
  static bool testbit_nat(const Positive &p, uint64_t n);
  /// Same, but with index in N
  static bool testbit(const Positive &p, const N &n);
  /// A version preserving positive numbers, and sending 0 to 1.
  static Positive of_nat(uint64_t n);
  static Positive of_uint_acc(const Uint &d, Positive acc);
  static N of_uint(const Uint &d);
  static Positive of_hex_uint_acc(const Uint0 &d, Positive acc);
  static N of_hex_uint(const Uint0 &d);
  static N of_num_uint(const Uint1 &d);
  static std::optional<Positive> of_int(const Signed_int &d);
  static std::optional<Positive> of_hex_int(const Signed_int0 &d);
  static std::optional<Positive> of_num_int(const Signed_int1 &d);
  static Uint to_little_uint(const Positive &p);
  static Uint to_uint(const Positive &p);
  static Uint0 to_little_hex_uint(const Positive &p);
  static Uint0 to_hex_uint(const Positive &p);
  static Uint1 to_num_uint(const Positive &p);
  static Uint1 to_num_hex_uint(const Positive &n);
  static Signed_int to_int(const Positive &n);
  static Signed_int0 to_hex_int(const Positive &p);
  static Signed_int1 to_num_int(const Positive &n);
  static Signed_int1 to_num_hex_int(const Positive &n);
  static bool eq_dec(const Positive &p, const Positive &x0);

  /// The Peano-like recursor function for `positive` (due to Daniel Schepler)
  template <typename P>
  static P peano_rect(P a, std::type_identity_t<crane::fn<P(Positive, P)>> f,
                      const Positive &p) {
    auto _pa0 = f(Positive::xh(), a);
    crane::fn<P(Positive)> f2 = [=](Positive _x0) -> P {
      return peano_rect<P>(
          _pa0,
          [=, f = f](const Positive &p0, const P &x) {
            return f(succ(Positive::xo(p0)), f(Positive::xo(p0), x));
          },
          _x0);
    };
    if (std::holds_alternative<Positive::XI>(p.v())) {
      const auto &[q] = std::get<Positive::XI>(p.v());
      return f(Positive::xo(crane::shared_child(q)), f2(*q));
    } else if (std::holds_alternative<Positive::XO>(p.v())) {
      const auto &[q] = std::get<Positive::XO>(p.v());
      return f2(*q);
    } else {
      return a;
    }
  }

  template <typename P, typename F1>
  static P peano_rec(P a, F1 &&f, const Positive &p) {
    return peano_rect<P>(std::move(a), f, p);
  }

  /// Earlier, the Peano-like recursor was built and proved in a way due to
  /// Conor McBride, see "The view from the left"
  struct PeanoView {
    // TYPES
    struct PeanoOne {};

    struct PeanoSucc {
      Positive p;
      std::shared_ptr<PeanoView> a1;
    };

    using variant_t = std::variant<PeanoOne, PeanoSucc>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    PeanoView() {}

    explicit PeanoView(PeanoOne _v) : v_(_v) {}

    explicit PeanoView(PeanoSucc _v) : v_(std::move(_v)) {}

    static PeanoView peanoone() { return PeanoView(PeanoOne{}); }

    static PeanoView peanosucc(Positive p,
                               crane::shared_child_slot<PeanoView> a1) {
      return PeanoView(PeanoSucc{std::move(p), a1.take()});
    }

    // MANIPULATORS
    ~PeanoView() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<PeanoView> {
        if (auto *_alt = std::get_if<PeanoSucc>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<PeanoView> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    PeanoView(const PeanoView &) = default;
    PeanoView &operator=(const PeanoView &) = default;
    PeanoView(PeanoView &&) = default;
    PeanoView &operator=(PeanoView &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F1>
      requires std::is_invocable_r_v<P, F1 &, Positive &, P &&>
    P PeanoView_iter(P a, F1 &&f, const Positive &_x) const {
      const PeanoView *_self = this;

      // Explicit stack for the non-tail recursion of PeanoView_iter.
      struct _call {
        const PeanoView *_self;
        const Positive *_x;
      };

      struct _after_PeanoView_iter {
        Positive p0;
      };

      using _frame = std::variant<_call, _after_PeanoView_iter>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, &_x});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, _x_ptr] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const Positive &_x = *_x_ptr;
          auto &&_sv = *_self;
          if (std::holds_alternative<PeanoView::PeanoOne>(_sv.v())) {
            _result = a;
          } else {
            const auto &[p0, q0] = std::get<PeanoView::PeanoSucc>(_sv.v());
            _stack.emplace_back(_after_PeanoView_iter{p0});
            _stack.emplace_back(_call{q0.get(), &p0});
          }
        } else {
          auto [p0] = std::move(std::get<_after_PeanoView_iter>(_popped));
          _stack.pop_back();
          _result = f(p0, std::move(_result));
        }
      }
      return _result;
    }

    PeanoView peanoView_xI(const Positive &) const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<PeanoView> _root{};
      std::shared_ptr<PeanoView> *_write = nullptr;
      const PeanoView *cur = this;
      while (true) {
        auto &&_sv = *cur;
        if (std::holds_alternative<PeanoView::PeanoOne>(_sv.v())) {
          auto _value = PeanoView::peanosucc(
              succ(Positive::xh()),
              PeanoView::peanosucc(Positive::xh(), PeanoView::peanoone()));
          (_write ? *(*_write = std::make_shared<PeanoView>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[p0, q0] = std::get<PeanoView::PeanoSucc>(_sv.v());
          auto _cell = PeanoView::PeanoSucc(
              succ(Positive::xi(p0)),
              std::make_shared<PeanoView>(
                  PeanoView::PeanoSucc(Positive::xi(p0), nullptr)));
          PeanoView &_node = _write ? *(*_write = std::make_shared<PeanoView>(
                                            std::move(_cell)))
                                    : _root.emplace(std::move(_cell));
          _write =
              &std::get<PeanoView::PeanoSucc>(
                  std::get<PeanoView::PeanoSucc>(_node.v_mut()).a1->v_mut())
                  .a1;
          cur = q0.get();
          continue;
        }
      }
      return std::move(*_root);
    }

    PeanoView peanoView_xO(const Positive &) const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<PeanoView> _root{};
      std::shared_ptr<PeanoView> *_write = nullptr;
      const PeanoView *cur = this;
      while (true) {
        auto &&_sv = *cur;
        if (std::holds_alternative<PeanoView::PeanoOne>(_sv.v())) {
          auto _value =
              PeanoView::peanosucc(Positive::xh(), PeanoView::peanoone());
          (_write ? *(*_write = std::make_shared<PeanoView>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[p0, q0] = std::get<PeanoView::PeanoSucc>(_sv.v());
          auto _cell = PeanoView::PeanoSucc(
              succ(Positive::xo(p0)),
              std::make_shared<PeanoView>(
                  PeanoView::PeanoSucc(Positive::xo(p0), nullptr)));
          PeanoView &_node = _write ? *(*_write = std::make_shared<PeanoView>(
                                            std::move(_cell)))
                                    : _root.emplace(std::move(_cell));
          _write =
              &std::get<PeanoView::PeanoSucc>(
                  std::get<PeanoView::PeanoSucc>(_node.v_mut()).a1->v_mut())
                  .a1;
          cur = q0.get();
          continue;
        }
      }
      return std::move(*_root);
    }

    template <typename P, typename F1>
    P PeanoView_rec(P f, F1 &&f0, const Positive &_x) const {
      return this->template PeanoView_rect<P>(std::move(f), f0, _x);
    }

    template <typename P, typename F1>
    P PeanoView_rect(P f, F1 &&f0, const Positive &_x) const {
      const PeanoView *_self = this;

      // Explicit stack for the non-tail recursion of PeanoView_rect.
      struct _call {
        const PeanoView *_self;
        const Positive *_x;
      };

      struct _after_PeanoView_rect {
        Positive p;
        std::shared_ptr<PeanoView> p1;
      };

      using _frame = std::variant<_call, _after_PeanoView_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, &_x});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, _x_ptr] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const Positive &_x = *_x_ptr;
          auto &&_sv = *_self;
          if (std::holds_alternative<PeanoView::PeanoOne>(_sv.v())) {
            _result = f;
          } else {
            const auto &[p, p1] = std::get<PeanoView::PeanoSucc>(_sv.v());
            _stack.emplace_back(_after_PeanoView_rect{p, p1});
            _stack.emplace_back(_call{p1.get(), &p});
          }
        } else {
          auto [p, p1] = std::move(std::get<_after_PeanoView_rect>(_popped));
          _stack.pop_back();
          _result = f0(p, *p1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static PeanoView peanoView(const Positive &p);
  static Reflect eqb_spec(const Positive &x, const Positive &y);
  /// First, we express Pos::compare_cont in term of Pos::compare
  static Comparison switch_Eq(Comparison c, Comparison c_);
  static Reflect leb_spec0(const Positive &x, const Positive &y);
  static Reflect ltb_spec0(const Positive &x, const Positive &y);

  struct Private_Dec {
    template <typename P, typename F2>
      requires std::is_invocable_r_v<P, F2 &, Positive &, Positive, const P &>
    static P max_case_strong(Positive n, Positive m0, F2 &&compat, const P &hl,
                             const P &hr) {
      CompareSpecT c =
          Datatypes::CompSpec2Type<Positive>(n, m0, compare(n, m0));
      switch (c) {
      case CompareSpecT::COMPGTT: {
        return compat(n, max(n, std::move(m0)), hl);
      }
      default: {
        return compat(m0, max(std::move(n), m0), hr);
      }
      }
    }

    template <typename P, typename F2>
    static P max_case(Positive n, Positive m0, F2 &&x, const P &x0,
                      const P &x1) {
      return max_case_strong<P>(
          std::move(n),
          std::move(m0),
          x,
          [=, x0 = x0]() { return x0; }(),
          [=, x1 = x1]() { return x1; }());
    }

    static bool max_dec(Positive n, Positive m0);

    template <typename P, typename F2>
      requires std::is_invocable_r_v<P, F2 &, Positive &, Positive, const P &>
    static P min_case_strong(Positive n, Positive m0, F2 &&compat, const P &hl,
                             const P &hr) {
      CompareSpecT c =
          Datatypes::CompSpec2Type<Positive>(n, m0, compare(n, m0));
      switch (c) {
      case CompareSpecT::COMPGTT: {
        return compat(m0, min(std::move(n), m0), hr);
      }
      default: {
        return compat(n, min(n, std::move(m0)), hl);
      }
      }
    }

    template <typename P, typename F2>
    static P min_case(Positive n, Positive m0, F2 &&x, const P &x0,
                      const P &x1) {
      return min_case_strong<P>(
          std::move(n),
          std::move(m0),
          x,
          [=, x0 = x0]() { return x0; }(),
          [=, x1 = x1]() { return x1; }());
    }

    static bool min_dec(Positive n, Positive m0);
  };

  template <typename P>
  static P max_case_strong(Positive n, Positive m0, const P &x, const P &x0) {
    return Private_Dec::max_case_strong<P>(
        std::move(n),
        std::move(m0),
        [](Positive, Positive, P x1) { return x1; },
        x,
        x0);
  }

  template <typename P>
  static P max_case(Positive n, Positive m0, const P &x, const P &x0) {
    return max_case_strong<P>(
        std::move(n),
        std::move(m0),
        [=, x = x]() { return x; }(),
        [=, x0 = x0]() { return x0; }());
  }

  static bool max_dec(Positive n, Positive m0);

  template <typename P>
  static P min_case_strong(Positive n, Positive m0, const P &x, const P &x0) {
    return Private_Dec::min_case_strong<P>(
        std::move(n),
        std::move(m0),
        [](Positive, Positive, P x1) { return x1; },
        x,
        x0);
  }

  template <typename P>
  static P min_case(Positive n, Positive m0, const P &x, const P &x0) {
    return min_case_strong<P>(
        std::move(n),
        std::move(m0),
        [=, x = x]() { return x; }(),
        [=, x0 = x0]() { return x0; }());
  }

  static bool min_dec(Positive n, Positive m0);
};

template <OrderedType X> struct Raw {
  using MX = OrderedTypeFacts<X>;
  using PX = KeyOrderedType<X>;
  using key = typename X::t;
  template <typename Elt> using t = List<std::pair<typename X::t, Elt>>;

  template <typename T1> static const t<T1> &empty() {
    static const t<T1> v = List<std::pair<typename X::t, T1>>::nil();
    return v;
  }

  template <typename T1>
  static bool is_empty(const List<std::pair<typename X::t, T1>> &l) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(l.v())) {
      return true;
    } else {
      return false;
    }
  }

  template <typename T1>
  static bool mem(typename X::t k,
                  const List<std::pair<typename X::t, T1>> &s) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(s.v())) {
      return false;
    } else {
      const auto &[p, l] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(s.v());
      const auto &[k_, _] = p;
      auto &&_sv = X::compare(k, k_);
      if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
        return false;
      } else if (
          std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
        return true;
      } else {
        return mem<T1>(std::move(k), *l);
      }
    }
  }

  template <typename T1>
  static std::optional<T1> find(typename X::t k,
                                const List<std::pair<typename X::t, T1>> &s) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(s.v())) {
      return std::optional<T1>();
    } else {
      const auto &[p, s_] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(s.v());
      const auto &[k_, x] = p;
      auto &&_sv = X::compare(k, k_);
      if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
        return std::optional<T1>();
      } else if (
          std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
        return std::make_optional<T1>(x);
      } else {
        return find<T1>(std::move(k), *s_);
      }
    }
  }

  template <typename T1>
  static t<T1> add(typename X::t k, const T1 &x,
                   const List<std::pair<typename X::t, T1>> &s) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(s.v())) {
      return List<std::pair<typename X::t, T1>>::cons(
          std::make_pair(std::move(k), x),
          List<std::pair<typename X::t, T1>>::nil());
    } else {
      const auto &[p, l] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(s.v());
      const auto &[k_, y] = p;
      auto &&_sv = X::compare(k, k_);
      if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
        return List<std::pair<typename X::t, T1>>::cons(
            std::make_pair(std::move(k), x), s);
      } else if (
          std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
        return List<std::pair<typename X::t, T1>>::cons(
            std::make_pair(std::move(k), x), crane::shared_child(l));
      } else {
        return List<std::pair<typename X::t, T1>>::cons(
            std::make_pair(k_, y), add<T1>(std::move(k), x, *l));
      }
    }
  }

  template <typename T1>
  static t<T1> remove(typename X::t k,
                      const List<std::pair<typename X::t, T1>> &s) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(s.v())) {
      return List<std::pair<typename X::t, T1>>::nil();
    } else {
      const auto &[p, l] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(s.v());
      const auto &[k_, x] = p;
      auto &&_sv = X::compare(k, k_);
      if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
        return s;
      } else if (
          std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
        return *l;
      } else {
        return List<std::pair<typename X::t, T1>>::cons(
            std::make_pair(k_, x), remove<T1>(std::move(k), *l));
      }
    }
  }

  template <typename T1>
  static t<T1> elements(List<std::pair<typename X::t, T1>> m0) {
    return m0;
  }

  template <typename T1, typename T2, typename F0>
  static T2 fold(F0 &&f, const List<std::pair<typename X::t, T1>> &m0, T2 acc) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(m0.v())) {
      return acc;
    } else {
      const auto &[p, m_] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m0.v());
      const auto &[k, e] = p;
      return fold<T1, T2>(f, *m_, f(k, e, std::move(acc)));
    }
  }

  template <typename T1, typename F0>
  static bool equal(F0 &&cmp, const List<std::pair<typename X::t, T1>> &m0,
                    const List<std::pair<typename X::t, T1>> &m_) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(m0.v())) {
      if (std::holds_alternative<
              typename List<std::pair<typename X::t, T1>>::Nil>(m_.v())) {
        return true;
      } else {
        return false;
      }
    } else {
      const auto &[p, l] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m0.v());
      const auto &[x, e] = p;
      if (std::holds_alternative<
              typename List<std::pair<typename X::t, T1>>::Nil>(m_.v())) {
        return false;
      } else {
        const auto &[p0, l_] =
            std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m_.v());
        const auto &[x_, e_] = p0;
        auto &&_sv = X::compare(x, x_);
        if (std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
          return cmp(e, e_) && equal<T1>(cmp, *l, *l_);
        } else {
          return false;
        }
      }
    }
  }

  template <typename T1, typename T2, typename F0>
  static t<T2> map(F0 &&f, const List<std::pair<typename X::t, T1>> &m0) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(m0.v())) {
      return List<std::pair<typename X::t, T2>>::nil();
    } else {
      const auto &[p, m_] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m0.v());
      const auto &[k, e] = p;
      return List<std::pair<typename X::t, T2>>::cons(std::make_pair(k, f(e)),
                                                      map<T1, T2>(f, *m_));
    }
  }

  template <typename T1, typename T2, typename F0>
  static t<T2> mapi(F0 &&f, const List<std::pair<typename X::t, T1>> &m0) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(m0.v())) {
      return List<std::pair<typename X::t, T2>>::nil();
    } else {
      const auto &[p, m_] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m0.v());
      const auto &[k, e] = p;
      return List<std::pair<typename X::t, T2>>::cons(
          std::make_pair(k, f(k, e)), mapi<T1, T2>(f, *m_));
    }
  }

  template <typename T1>
  static List<std::pair<key, T1>>
  option_cons(typename X::t k, const std::optional<T1> &o,
              List<std::pair<typename X::t, T1>> l) {
    if (o.has_value()) {
      const T1 &e = *o;
      return List<std::pair<typename X::t, T1>>::cons(
          std::make_pair(std::move(k), e), std::move(l));
    }
    return l;
  }

  template <typename T1, typename T2, typename T3, typename F0>
  static t<T3> map2_l(F0 &&f, const List<std::pair<typename X::t, T1>> &m0) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(m0.v())) {
      return List<std::pair<typename X::t, T3>>::nil();
    } else {
      const auto &[p, l] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m0.v());
      const auto &[k, e] = p;
      return option_cons<T3>(k,
                             f(std::make_optional<T1>(e), std::optional<T2>()),
                             map2_l<T1, T2, T3>(f, *l));
    }
  }

  template <typename T1, typename T2, typename T3, typename F0>
  static t<T3> map2_r(F0 &&f, const List<std::pair<typename X::t, T2>> &m_) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T2>>::Nil>(m_.v())) {
      return List<std::pair<typename X::t, T3>>::nil();
    } else {
      const auto &[p, l_] =
          std::get<typename List<std::pair<typename X::t, T2>>::Cons>(m_.v());
      const auto &[k, e_] = p;
      return option_cons<T3>(k,
                             f(std::optional<T1>(), std::make_optional<T2>(e_)),
                             map2_r<T1, T2, T3>(f, *l_));
    }
  }

  template <typename T1, typename T2, typename T3, typename F0>
  static t<T3> map2(F0 &&f, List<std::pair<typename X::t, T1>> m0,
                    const t<T2> &x) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(m0.v())) {
      return map2_r<T1, T2, T3>(f, x);
    } else {
      const auto &[p, l] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m0.v());
      const auto &[k, e] = p;
      auto map2_aux_impl = [&](auto &_self_map2_aux,
                               const List<std::pair<typename X::t,
                                                    T2>> &m_)
          -> List<std::pair<typename X::t, T3>> {
        if (std::holds_alternative<
                typename List<std::pair<typename X::t, T2>>::Nil>(m_.v())) {
          return map2_l<T1, T2, T3>(f, m0);
        } else {
          const auto &[p0, l_] =
              std::get<typename List<std::pair<typename X::t, T2>>::Cons>(
                  m_.v());
          const auto &[k_, e_] = p0;
          auto &&_sv = X::compare(k, k_);
          if (std::holds_alternative<typename Compare<typename X::t>::LT>(
                  _sv.v())) {
            return option_cons<T3>(
                k, f(std::make_optional<T1>(e), std::optional<T2>()),
                map2<T1, T2, T3>(f, *l, m_));
          } else if (
              std::holds_alternative<typename Compare<typename X::t>::EQ>(
                  _sv.v())) {
            return option_cons<T3>(
                k, f(std::make_optional<T1>(e), std::make_optional<T2>(e_)),
                map2<T1, T2, T3>(f, *l, *l_));
          } else {
            return option_cons<T3>(
                k_, f(std::optional<T1>(), std::make_optional<T2>(e_)),
                _self_map2_aux(_self_map2_aux, *l_));
          }
        }
      };
      auto map2_aux = [&](const List<std::pair<typename X::t,
                                               T2>> &m_)
          -> List<std::pair<typename X::t, T3>> {
        return map2_aux_impl(map2_aux_impl, m_);
      };
      return map2_aux(x);
    }
  }

  template <typename T1, typename T2>
  static t<std::pair<std::optional<T1>, std::optional<T2>>>
  combine(List<std::pair<typename X::t, T1>> m0, const t<T2> &x) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(m0.v())) {
      return map<T2, std::pair<std::optional<T1>, std::optional<T2>>>(
          [](const T2 &e_) {
            return std::make_pair(std::optional<T1>(),
                                  std::make_optional<T2>(e_));
          },
          x);
    } else {
      const auto &[p, l] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m0.v());
      const List<std::pair<typename X::t, T1>> &l_value = *l;
      const auto &[k, e] = p;
      auto combine_aux_impl = [&](auto &_self_combine_aux,
                                  const List<std::pair<typename X::t,
                                                       T2>> &m_)
          -> List<std::pair<typename X::t, std::pair<std::optional<T1>, std::optional<T2>>>> {
        if (std::holds_alternative<
                typename List<std::pair<typename X::t, T2>>::Nil>(m_.v())) {
          return map<T1, std::pair<std::optional<T1>, std::optional<T2>>>(
              [](const T1 &e0) {
                return std::make_pair(std::make_optional<T1>(e0),
                                      std::optional<T2>());
              },
              m0);
        } else {
          const auto &[p0, l_] =
              std::get<typename List<std::pair<typename X::t, T2>>::Cons>(
                  m_.v());
          const auto &[k_, e_] = p0;
          auto &&_sv = X::compare(k, k_);
          if (std::holds_alternative<typename Compare<typename X::t>::LT>(
                  _sv.v())) {
            return List<std::pair<
                typename X::t,
                std::pair<std::optional<T1>, std::optional<T2>>>>::cons(
                std::make_pair(k, std::make_pair(std::make_optional<T1>(e),
                                                 std::optional<T2>())),
                combine<T1, T2>(l_value, m_));
          } else if (
              std::holds_alternative<typename Compare<typename X::t>::EQ>(
                  _sv.v())) {
            return List<std::pair<
                typename X::t,
                std::pair<std::optional<T1>, std::optional<T2>>>>::cons(
                std::make_pair(k, std::make_pair(std::make_optional<T1>(e),
                                                 std::make_optional<T2>(e_))),
                combine<T1, T2>(l_value, *l_));
          } else {
            return List<std::pair<
                typename X::t,
                std::pair<std::optional<T1>, std::optional<T2>>>>::cons(
                std::make_pair(k_, std::make_pair(std::optional<T1>(),
                                                  std::make_optional<T2>(e_))),
                _self_combine_aux(_self_combine_aux, *l_));
          }
        }
      };
      auto combine_aux = [&](const List<std::pair<typename X::t,
                                                  T2>> &m_)
          -> List<std::pair<typename X::t, std::pair<std::optional<T1>, std::optional<T2>>>> {
        return combine_aux_impl(combine_aux_impl, m_);
      };
      return combine_aux(x);
    }
  }

  template <typename T1, typename T2, typename T3>
  static T3
  fold_right_pair(const std::type_identity_t<crane::fn<T3(T1, T2, T3)>> &f,
                  const List<std::pair<T1, T2>> &l, T3 i) {
    return l.template fold_right<T3>(
        [=, f = f](const std::pair<T1, T2> &p, const T3 &x) {
          return f(p.first, p.second, x);
        },
        std::move(i));
  }

  template <typename T1, typename T2, typename T3>
  static List<std::pair<key, T3>> map2_alt(
      const std::type_identity_t<
          crane::fn<std::optional<T3>(std::optional<T1>,
                                      std::optional<T2>)>> &f,
      List<std::pair<typename X::t, T1>> m0,
      const List<std::pair<typename X::t, T2>> &m_) {
    List<std::pair<typename X::t,
                   std::pair<std::optional<T1>, std::optional<T2>>>> m1 =
        combine<T1, T2>(std::move(m0), m_);
    List<std::pair<typename X::t, std::optional<T3>>> m2 = map<
        std::pair<std::optional<T1>, std::optional<T2>>, std::optional<T3>>(
        [=, f = f](const std::pair<std::optional<T1>, std::optional<T2>> &p) {
          return f(p.first, p.second);
        },
        m1);
    return fold_right_pair<key, std::optional<T3>, List<std::pair<key, T3>>>(
        option_cons<T3>, m2, List<std::pair<key, T3>>::nil());
  }

  template <typename T1, typename T2>
  static std::optional<std::pair<std::optional<T1>, std::optional<T2>>>
  at_least_one(const std::optional<T1> &o, const std::optional<T2> &o_) {
    if (o.has_value()) {
      return std::make_optional<std::pair<std::optional<T1>,
                                          std::optional<T2>>>(
          std::make_pair(o, o_));
    }
    if (o_.has_value()) {
      return std::make_optional<std::pair<std::optional<T1>,
                                          std::optional<T2>>>(
          std::make_pair(o, o_));
    }
    return std::optional<std::pair<std::optional<T1>, std::optional<T2>>>();
  }

  template <typename T1, typename T2, typename T3, typename F0>
  static std::optional<T3>
  at_least_one_then_f(F0 &&f, const std::optional<T1> &o,
                      const std::optional<T2> &o_) {
    if (o.has_value()) {
      return f(o, o_);
    }
    if (o_.has_value()) {
      return f(o, o_);
    }
    return std::optional<T3>();
  }
};

template <OrderedType X> struct Make {
  using Raw = Raw<X>;
  using E = X;
  using key = typename E::t;

  template <typename elt> struct slist {
    typename Raw::template t<elt> this_;
  };

  template <typename Elt> using t = slist<Elt>;

  template <typename T1> static const t<T1> &empty() {
    static const t<T1> v = slist<T1>{Raw::template empty<T1>()};
    return v;
  }

  template <typename T1> static bool is_empty(const slist<T1> &m0) {
    return Raw::template is_empty<T1>(m0.this_);
  }

  template <typename T1>
  static t<T1> add(typename X::t x, const T1 &e, const slist<T1> &m0) {
    return slist<T1>{Raw::template add<T1>(std::move(x), e, m0.this_)};
  }

  template <typename T1>
  static std::optional<T1> find(typename X::t x, const slist<T1> &m0) {
    return Raw::template find<T1>(std::move(x), m0.this_);
  }

  template <typename T1>
  static t<T1> remove(typename X::t x, const slist<T1> &m0) {
    return slist<T1>{Raw::template remove<T1>(std::move(x), m0.this_)};
  }

  template <typename T1> static bool mem(typename X::t x, const slist<T1> &m0) {
    return Raw::template mem<T1>(std::move(x), m0.this_);
  }

  template <typename T1, typename T2, typename F0>
  static t<T2> map(F0 &&f, const slist<T1> &m0) {
    return slist<T2>{Raw::template map<T1, T2>(f, m0.this_)};
  }

  template <typename T1, typename T2, typename F0>
  static t<T2> mapi(F0 &&f, const slist<T1> &m0) {
    return slist<T2>{Raw::template mapi<T1, T2>(f, m0.this_)};
  }

  template <typename T1, typename T2, typename T3, typename F0>
  static t<T3> map2(F0 &&f, const slist<T1> &m0, const slist<T2> &m_) {
    return slist<T3>{Raw::template map2<T1, T2, T3>(f, m0.this_, m_.this_)};
  }

  template <typename T1>
  static List<std::pair<key, T1>> elements(const slist<T1> &m0) {
    return Raw::template elements<T1>(m0.this_);
  }

  template <typename T1> static uint64_t cardinal(const slist<T1> &m0) {
    return m0.this_.length();
  }

  template <typename T1, typename T2, typename F0>
  static T2 fold(F0 &&f, const slist<T1> &m0, const T2 &i) {
    return Raw::template fold<T1, T2>(f, m0.this_, i);
  }

  template <typename T1, typename F0>
  static bool equal(F0 &&cmp, const slist<T1> &m0, const slist<T1> &m_) {
    return Raw::template equal<T1>(cmp, m0.this_, m_.this_);
  }
};

struct Positive_as_OT {
  using t = Positive;
  static Compare<Positive> compare(const Positive &x, const Positive &y);
  static bool eq_dec(const Positive &x, const Positive &y);
};

using Coq_Positive_as_OT = Coq_Pos;

struct SameNamedFileModules {
  using PM = Make<Positive_as_OT>;
  using P2 = Coq_Positive_as_OT;
  static inline const PM::t<uint64_t> m =
      PM::add<uint64_t>(Positive::xh(), UINT64_C(2), PM::empty<uint64_t>());
  static inline const uint64_t found = []() -> uint64_t {
    auto _cs = PM::find<uint64_t>(Positive::xh(), m);
    if (_cs.has_value()) {
      const uint64_t &v = *_cs;
      return v;
    } else {
      return 0;
    }
  }();
  static inline const bool larger =
      Coq_Pos::eqb(P2::max(Positive::xi(Positive::xh()),
                           Positive::xo(Positive::xo(Positive::xh()))),
                   Positive::xo(Positive::xo(Positive::xh())));
};

template <typename A>
CompSpecT<A> Datatypes::CompSpec2Type(const A &, const A &, Comparison x) {
  return CompareSpec2Type(x);
}
