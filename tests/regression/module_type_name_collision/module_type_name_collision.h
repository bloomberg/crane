#pragma once
/// @file
/// Crane bug: a *file* whose name matches a type declared in it, compared
/// case-insensitively, collides with that type in the generated C++, and the
/// module wins.
///
/// ExtLib's `Structures/Monad.v` declares the class `Monad`. Crane emits a
/// struct (namespace-like) `Monad` for the file and a concept `Monad` for the
/// class, in the same scope.
///
/// Expected: one of the two is renamed. Actual: error: redefinition of 'Monad'
/// as different kind of symbol error: 'Monad' is not a class, namespace, or
/// enumeration
///
/// `Crane Extraction Blacklist Monad` works around it by renaming the module.
/// This test also shows the instance-qualification bug of
/// `monad_instance_missing` ("no member named 'opt_monad'"), which is why that
/// one blacklists `Monad` to isolate it.
///
/// Seen in Vellvm on five names at once -- `CFG`, `Compare`, `Functor`, `EOU`,
/// `Monad`. Two of the symptoms are worse than a redefinition error: the record
/// `cfg` in `Syntax/CFG.v` came out with no name at all, and everything in
/// `Semantics/Operations/Compare.v` was emitted *inside* the stdlib `Compare`
/// inductive's struct, which dragged it thousands of lines ahead of every
/// definition it refers to.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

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
struct Nat;
template <typename X> struct Opt;

struct ModuleTypeNameCollision {
  static Opt<Nat> use(Nat n);
};

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in nat can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`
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
    const Nat *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[p] = std::get<Nat::S>(_sv.v());
        auto _cell = Nat::S(nullptr);
        Nat &_node =
            _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<Nat::S>(_node.v_mut()).a0;
        cur = p.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct Monad0 {
  template <Monad MonadI, typename T>
  static typename MonadI::template m<T> ret(const T &x);
  template <Monad MonadI, typename T, typename U, typename F1>
  static typename MonadI::template m<U> bind(typename MonadI::template m<T> x,
                                             F1 &&x0);
};

template <typename X> struct Opt {
  // TYPES
  struct None {};

  struct Some {
    X x;
  };

  using variant_t = std::variant<None, Some>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Opt() {}

  explicit Opt(None _v) : v_(_v) {}

  explicit Opt(Some _v) : v_(std::move(_v)) {}

  template <typename CraneU>
  Opt(const Opt<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Opt<CraneU>::None>(_other.v())) {
            return None{};
          } else {
            const auto &[x] = std::get<typename Opt<CraneU>::Some>(_other.v());
            return Some{[&]() -> X {
              if constexpr (crane_convertible<X, const CraneU &>) {
                return crane_convert<X>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Opt<X> none() { return Opt<X>(None{}); }

  static Opt<X> some(X x) { return Opt<X>(Some{std::move(x)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct opt_monad {
  template <typename CraneA0> using m = Opt<CraneA0>;

  template <typename CraneA0> static Opt<CraneA0> ret(CraneA0 x) {
    return Opt<CraneA0>::some(std::move(x));
  }

  template <typename CraneA0, typename CraneA1>
  static Opt<CraneA1> bind(Opt<CraneA0> c, crane::fn<Opt<CraneA1>(CraneA0)> k) {
    if (std::holds_alternative<typename Opt<CraneA0>::None>(c.v_mut())) {
      return Opt<CraneA1>::none();
    } else {
      auto &[x] = std::get<typename Opt<CraneA0>::Some>(c.v_mut());
      return k(std::move(x));
    }
  }
};

static_assert(Monad<opt_monad>);
Opt<Nat> double_(Nat n);

template <Monad MonadI, typename T>
typename MonadI::template m<T> Monad0::ret(const T &x) {
  return MonadI::template ret<T>(x);
}

template <Monad MonadI, typename T, typename U, typename F1>
typename MonadI::template m<U> Monad0::bind(typename MonadI::template m<T> x,
                                            F1 &&x0) {
  return MonadI::template bind<T, U>(std::move(x), x0);
}
