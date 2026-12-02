#pragma once
/// @file
/// Crane bug: a family-sum alias (`AllE := aE +' bE +' cE`) applied at an index
/// expands with the *inner* sums indexed `std::any`, while matches and
/// constructors on the same value index them at the real index.
///
/// Observed (0b9b536f0): c_of(const Sum1\<AE, Sum1\<BE, cE, std::any\>, T1\>
/// \&e) // parameter: inner index std::any ... std::holds_alternative\<typename
/// Sum1\<BE, cE, T1\>::Inl1\>(a0.v()) // match: inner index T1
/// c_of\<std::monostate\>( Sum1\<AE, Sum1\<BE, cE, std::any\>,
/// std::monostate\>::inr1( Sum1\<BE, cE, std::monostate\>::inr1(...))) // ctor:
/// inner index monostate In ITree,
/// `(E1 +' (E2 +' E3)) X = sum1 E1 (E2 +' E3) X`, and `inr1`'s payload is
/// `sum1 E2 E3 X`: the same X at every level. Diagnostic (libc++): error:
/// static assertion failed due to requirement 'value != __not_found': type not
/// found in type list (One consistent spelling is needed; the alias's
/// `std::any` inside is the odd one out.)
///
/// Reduced from Vellvm, `Semantics/Denotation.v:832`
/// `exc_of_event {X} (e : CFGEtop X) : option exc` (match eight `inr1`s deep):
/// the two remaining find_index static_asserts on 0b9b536f0.

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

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

  bool eqb(const Nat &m) const {
    // Tail recursion as a loop.
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return true;
        } else {
          return false;
        }
      } else {
        const auto &[n_] = std::get<Nat::S>(_sv.v());
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return false;
        } else {
          const auto &[m_] = std::get<Nat::S>(cur_m->v());
          cur = n_.get();
          cur_m = m_.get();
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

struct NestedSumIndexMismatch {
  enum class AE { A };
  enum class BE { B };

  struct cE {
    // DATA
    Nat a0;

    // ACCESSORS
    cE clone() const { return {a0}; }

    // CREATORS
    static cE c(Nat a0) { return {std::move(a0)}; }
  };

  template <typename X> using AllE = Sum1<AE, Sum1<BE, cE, crane::obj>, X>;

  template <typename X>
  static std::optional<Nat>
  c_of(const Sum1<AE, Sum1<BE, cE, crane::obj>, X> &e) {
    if (std::holds_alternative<
            typename Sum1<AE, Sum1<BE, cE, crane::obj>, X>::Inl1>(e.v())) {
      return std::optional<Nat>();
    } else {
      const auto &[s] =
          std::get<typename Sum1<AE, Sum1<BE, cE, crane::obj>, X>::Inr1>(e.v());
      if (std::holds_alternative<Sum1<BE, cE, crane::obj>::Inl1>(s.v())) {
        return std::optional<Nat>();
      } else {
        const auto &[c] = std::get<Sum1<BE, cE, crane::obj>::Inr1>(s.v());
        const auto &_sv1 = crane::any_cast<cE>(c);
        const auto &[n] = _sv1;
        return std::make_optional<Nat>(n);
      }
    }
  }

  static inline const bool is_three = []() -> bool {
    auto _cs = c_of<std::monostate>(
        Sum1<AE, Sum1<BE, cE, crane::obj>, std::monostate>::inr1(
            Sum1<BE, cE, std::monostate>::inr1(
                cE::c(Nat::s(Nat::s(Nat::s(Nat::o())))))));
    if (_cs.has_value()) {
      const Nat &n = *_cs;
      return n.eqb(Nat::s(Nat::s(Nat::s(Nat::o()))));
    } else {
      return false;
    }
  }();
};
