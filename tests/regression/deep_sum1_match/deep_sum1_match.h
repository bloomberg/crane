#pragma once
/// @file
/// Crane bug: a match on a family sum several `inr1`s deep still switches
/// to `std::any_cast<Sum1<std::any, std::any, std::any>>` partway down
/// (8655b62ec fixed the three-deep case, nested_sum1_match_loses_type).
///
/// Observed (bac0be39f), matching `inr1 (inr1 (inr1 (inr1 (inl1 (E5 n)))))`
/// over `e1 +' e2 +' e3 +' e4 +' e5 +' e6`:
/// auto \&\&_sv1 = std::any_cast\<Sum1\<std::any, std::any, std::any\>\>(a00);
/// ... std::get\<typename Sum1\<std::any, std::any,
/// std::any\>::Inr1\>(_sv1.v()) ...
/// ... a01.v() ...       // a01 : std::any
/// Diagnostic:
/// error: no member named 'v' in 'std::any'
///
/// Reduced from Vellvm, <tt>Semantics/Denotation\.v:834</tt> `exc_of_event`
/// (nine levels: <tt>inr1 (inr1 \.\.\. (inl1 (LLVMExc x))))</tt>) over the
/// twelve-family `CFGEtop`: one of Vellvm's twelve remaining errors on
/// bac0be39f.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;
template <typename E1, typename E2, typename X> struct Sum1;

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

  bool eqb(const Nat &m) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const Nat *_loop_self = this;
    const Nat *_loop_m = &m;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return true;
        } else {
          return false;
        }
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return false;
        } else {
          const auto &[a00] = std::get<typename Nat::S>(_loop_m->v());
          _loop_self = crane_raw(a0);
          _loop_m = crane_raw(a00);
        }
      }
    }
  }
};

/// Sum of type constructors `Type -> Type`.
///
/// `sum1 : (Type -> Type) -> (Type -> Type) -> (Type -> Type)`.
template <typename E1, typename E2, typename X> struct Sum1 {
  // TYPES
  struct Inl1 {
    crane::rebind_t<E1, X> a0;
  };

  struct Inr1 {
    crane::rebind_t<E2, X> a0;
  };

  using variant_t = std::variant<Inl1, Inr1>;
  using crane_family_tag = void;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum1() {}

  explicit Sum1(Inl1 _v) : v_(std::move(_v)) {}

  explicit Sum1(Inr1 _v) : v_(std::move(_v)) {}

  template <typename CraneU0, typename CraneU1, typename CraneU2>
  Sum1(const Sum1<CraneU0, CraneU1, CraneU2> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<
                  typename Sum1<CraneU0, CraneU1, CraneU2>::Inl1>(_other.v())) {
            const auto &[a0] =
                std::get<typename Sum1<CraneU0, CraneU1, CraneU2>::Inl1>(
                    _other.v());
            return Inl1{[&]() -> E1 {
              if constexpr (crane_convertible<E1, const CraneU0 &>) {
                return crane_convert<E1>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] =
                std::get<typename Sum1<CraneU0, CraneU1, CraneU2>::Inr1>(
                    _other.v());
            return Inr1{[&]() -> E2 {
              if constexpr (crane_convertible<E2, const CraneU1 &>) {
                return crane_convert<E2>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Sum1<E1, E2, X> inl1(crane::rebind_t<E1, X> a0) {
    return Sum1<E1, E2, X>(Inl1{std::move(a0)});
  }

  static Sum1<E1, E2, X> inr1(crane::rebind_t<E2, X> a0) {
    return Sum1<E1, E2, X>(Inr1{std::move(a0)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct DeepSum1Match {
  enum class E1 { E1 };
  enum class E2 { E2 };
  enum class E3 { E3 };
  enum class E4 { E4 };

  struct e5 {
    // DATA
    Nat a0;

    // ACCESSORS
    e5 clone() const { return {a0}; }

    // CREATORS
    static e5 E6_(Nat a0) { return {std::move(a0)}; }
  };

  enum class E6 { E6 };
  template <typename x>
  using AllE =
      Sum1<E1, Sum1<E2, Sum1<E3, Sum1<E4, Sum1<e5, E6, crane::obj>, crane::obj>,
                             crane::obj>,
                    crane::obj>,
           x>;

  template <typename T1>
  static std::optional<Nat> get5(
      const Sum1<
          E1, Sum1<E2, Sum1<E3, Sum1<E4, Sum1<e5, E6, crane::obj>, crane::obj>,
                            crane::obj>,
                   crane::obj>,
          T1> &e) {
    if (std::holds_alternative<typename Sum1<
            E1,
            Sum1<E2, Sum1<E3, Sum1<E4, Sum1<e5, E6, crane::obj>, crane::obj>,
                          crane::obj>,
                 crane::obj>,
            T1>::Inl1>(e.v())) {
      return std::optional<Nat>();
    } else {
      const auto &[a0] = std::get<typename Sum1<
          E1, Sum1<E2, Sum1<E3, Sum1<E4, Sum1<e5, E6, crane::obj>, crane::obj>,
                            crane::obj>,
                   crane::obj>,
          T1>::Inr1>(e.v());
      if (std::holds_alternative<typename Sum1<
              E2, Sum1<E3, Sum1<E4, Sum1<e5, E6, crane::obj>, crane::obj>,
                       crane::obj>,
              crane::obj>::Inl1>(a0.v())) {
        return std::optional<Nat>();
      } else {
        const auto &[a00] = std::get<typename Sum1<
            E2, Sum1<E3, Sum1<E4, Sum1<e5, E6, crane::obj>, crane::obj>,
                     crane::obj>,
            crane::obj>::Inr1>(a0.v());
        if (std::holds_alternative<typename Sum1<
                E3, Sum1<E4, Sum1<e5, E6, crane::obj>, crane::obj>,
                crane::obj>::Inl1>(a00.v())) {
          return std::optional<Nat>();
        } else {
          const auto &[a01] = std::get<
              typename Sum1<E3, Sum1<E4, Sum1<e5, E6, crane::obj>, crane::obj>,
                            crane::obj>::Inr1>(a00.v());
          if (std::holds_alternative<
                  typename Sum1<E4, Sum1<e5, E6, crane::obj>,
                                crane::obj>::Inl1>(a01.v())) {
            return std::optional<Nat>();
          } else {
            const auto &[a02] = std::get<
                typename Sum1<E4, Sum1<e5, E6, crane::obj>, crane::obj>::Inr1>(
                a01.v());
            if (std::holds_alternative<typename Sum1<e5, E6, crane::obj>::Inl1>(
                    a02.v())) {
              const auto &[a03] =
                  std::get<typename Sum1<e5, E6, crane::obj>::Inl1>(a02.v());
              const auto &_sv4 = crane::any_cast<e5>(a03);
              const auto &[a04] = _sv4;
              return std::make_optional<Nat>(a04);
            } else {
              return std::optional<Nat>();
            }
          }
        }
      }
    }
  }

  static inline const bool is_three = []() -> bool {
    auto _cs = get5<std::monostate>(Sum1<
        E1, Sum1<E2, Sum1<E3, Sum1<E4, Sum1<e5, E6, crane::obj>, crane::obj>,
                          crane::obj>,
                 crane::obj>,
        std::monostate>::inr1(Sum1<
        E2, Sum1<E3, Sum1<E4, Sum1<e5, E6, std::monostate>, std::monostate>,
                 std::monostate>,
        std::monostate>::inr1(
        Sum1<E3, Sum1<E4, Sum1<e5, E6, std::monostate>, std::monostate>,
             std::monostate>::inr1(
            Sum1<E4, Sum1<e5, E6, std::monostate>, std::monostate>::inr1(
                Sum1<e5, E6, std::monostate>::inl1(
                    e5::E6_(Nat::s(Nat::s(Nat::s(Nat::o()))))))))));
    if (_cs.has_value()) {
      const Nat &n = *_cs;
      return n.eqb(Nat::s(Nat::s(Nat::s(Nat::o()))));
    } else {
      return false;
    }
  }();
};
