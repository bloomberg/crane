#pragma once
/// @file
/// Crane bug: a top-level typeclass instance is qualified with the extraction
/// module's name at its use sites.
///
/// EOU_monad is defined at top level and emitted there, correctly:
///
/// struct EOU_monad { ... };
/// static_assert(Monad\<EOU_monad\>);
///
/// but every use inside the extracted module names it as a member of that
/// module:
///
/// Monad::template bind\<MonadInstanceMissing::EOU_monad, Nat, Nat\>(...)
///
/// Expected: <tt>Monad::template bind\<EOU_monad, Nat, Nat\>(\.\.\.)</tt>.
/// Actual:   error: no member named 'EOU_monad' in 'MonadInstanceMissing' (x2)
///
/// Seen in Vellvm as "use of undeclared identifier 'EOU_monad'", 26 times.
///
/// The `Crane Extraction Blacklist Monad` line is needed to keep this test
/// down to one bug; without it the module/concept name collision in
/// `monad_name_collision` fires first.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;
template <typename X> struct EOU;
struct EOU_monad;
template <typename I>
concept Monad = requires {
  typename I::template m<crane::obj>;
  {
    I::template ret<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
  {
    I::template bind<crane::obj, crane::obj>(
        std::declval<typename I::template m<crane::obj>>(),
        std::declval<crane::fn<typename I::template m<crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
};

struct MonadInstanceMissing {
  static EOU<Nat> use(Nat n);
};

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O.
/// Numbers in nat can be denoted using a decimal notation;
/// e.g. `3%nat` abbreviates `S (S (S O))`
struct Nat {
  // TYPES
  struct O {};

  struct S {
    std::shared_ptr<Nat> a0;
  };

  using variant_t = std::variant<O, S>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Nat() {}

  explicit Nat(O _v) : v_(_v) {}

  explicit Nat(S _v) : v_(std::move(_v)) {}

  static Nat o() { return Nat(O{}); }

  static Nat s(crane::shared_child_slot<Nat> a0) { return Nat(S{a0.take()}); }

  // MANIPULATORS
  ~Nat() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat> {
      if (auto *_alt = std::get_if<S>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Nat> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Nat(const Nat &) = default;
  Nat &operator=(const Nat &) = default;
  Nat(Nat &&) = default;
  Nat &operator=(Nat &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        auto _cell = typename Nat::S(nullptr);
        Nat &_node =
            (_write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename Nat::S>(_node.v_mut()).a0;
        _loop_self = crane_raw(a0);
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct Monad0 {
  /// @tparam _tcI0 instance of class Monad
  template <Monad _tcI0, typename T2>
  static typename _tcI0::template m<T2> ret(const T2 &x);
  /// @tparam _tcI0 instance of class Monad
  template <Monad _tcI0, typename T2, typename T3, typename F1>
  static typename _tcI0::template m<T3> bind(typename _tcI0::template m<T2> x,
                                             F1 &&x0);
};

template <typename X> struct EOU {
  // TYPES
  struct Raise_error {
    Nat s;
  };

  struct Raise_ret {
    X x;
  };

  using variant_t = std::variant<Raise_error, Raise_ret>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  EOU() {}

  explicit EOU(Raise_error _v) : v_(std::move(_v)) {}

  explicit EOU(Raise_ret _v) : v_(std::move(_v)) {}

  template <typename CraneU>
  EOU(const EOU<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename EOU<CraneU>::Raise_error>(
                  _other.v())) {
            const auto &[s] =
                std::get<typename EOU<CraneU>::Raise_error>(_other.v());
            return Raise_error{s};
          } else {
            const auto &[x] =
                std::get<typename EOU<CraneU>::Raise_ret>(_other.v());
            return Raise_ret{[&]() -> X {
              if constexpr (crane_convertible<X, const CraneU &>) {
                return crane_convert<X>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static EOU<X> raise_error(Nat s) { return EOU<X>(Raise_error{std::move(s)}); }

  static EOU<X> raise_ret(X x) { return EOU<X>(Raise_ret{std::move(x)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct EOU_monad {
  template <typename CraneA0> using m = EOU<CraneA0>;

  template <typename CraneA0> static EOU<CraneA0> ret(CraneA0 x) {
    return EOU<CraneA0>::raise_ret(std::move(x));
  }

  template <typename CraneA0, typename CraneA1>
  static EOU<CraneA1> bind(EOU<CraneA0> c, crane::fn<EOU<CraneA1>(CraneA0)> k) {
    if (std::holds_alternative<typename EOU<CraneA0>::Raise_error>(c.v_mut())) {
      auto &[s0] = std::get<typename EOU<CraneA0>::Raise_error>(c.v_mut());
      return EOU<CraneA1>::raise_error(std::move(s0));
    } else {
      auto &[x0] = std::get<typename EOU<CraneA0>::Raise_ret>(c.v_mut());
      return k(std::move(x0));
    }
  }
};

static_assert(Monad<EOU_monad>);
EOU<Nat> double0(Nat n);

template <Monad _tcI0, typename T2>
typename _tcI0::template m<T2> Monad0::ret(const T2 &x) {
  return _tcI0::template ret<T2>(x);
}

template <Monad _tcI0, typename T2, typename T3, typename F1>
typename _tcI0::template m<T3> Monad0::bind(typename _tcI0::template m<T2> x,
                                            F1 &&x0) {
  return _tcI0::template bind<T2, T3>(std::move(x), x0);
}
