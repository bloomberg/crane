#pragma once
/// @file
/// A class whose dependence on another class is carried by a {e third} type.
///
/// ToDvalueBase in Vellvm takes one parameter, `I`, and declares one field
/// whose type is dvalue_base.  dvalue_base is a `Variant` declared in the
/// same `Section` as a `Context {Pa : Params}`, so discharge turns it into
/// `Dvalue_base<ptr, iptr>` --- and those two names are fields of Params,
/// which ToDvalueBase never mentions.  The dependence is real, it is present
/// in the discharged C++ type, and it appears nowhere in the class's own
/// signature.
///
/// {b Why <tt>Gen_decls\.promoted_resolutions</tt> loses it, stated before the
/// fix.}
/// That function has two sources.  `class_promoted_vars class_ref` gives the
/// class's own promoted variables, and ToDvalueBase has none --- `I` is an
/// ordinary parameter.  The nested branch fires only on a field whose type is
/// `Tglob (r, _, _)` with <tt>Table\.is_typeclass r</tt>, and dvalue_base is an
/// inductive.  So both sources come up empty, every name in the field's type
/// is unresolved, and ptr and iptr fall through to the file-scope
/// `using ptr = std::any;`.
///
/// That is a {e third} way to lose a resolution, and neither docstring at the
/// site records it.  The two that are recorded are "promotion was required
/// here and the class contributed none" (`promoted_resolutions`) and "the
/// owner was given concretely, so the path is gone while the name survives"
/// (`class_arg_type`).  This one is "the dependence is carried by a non-class
/// type in the field, where nothing looks".
///
/// Contrast `tests/wip/hk_class_field_result_cast_to_concept`, which put the
/// dependence in an explicit `Context` on a definition and did {e not}
/// reproduce this: there every position resolved correctly.  Paraphrasing a
/// dependence is not reproducing it; the `Variant` in the section is the
/// load-bearing part.
///
/// Reduced from the Vellvm-side session's ToDvalueBase source (h:12843).

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;
template <typename ptr, typename iptr> struct Dvalue_base;
struct natParams;
struct natToBase;
using ptr = crane::obj;
using iptr = crane::obj;
template <typename I>
concept Params = requires {
  typename I::ptr;
  typename I::iptr;
} && (requires {
  {
    I::nullp()
  }
  -> std::convertible_to<typename I::ptr>;
} || requires {
  {
    I::nullp
  }
  -> std::convertible_to<typename I::ptr>;
}) &&
  (requires {
    {
      I::zeroi()
    }
    -> std::convertible_to<typename I::iptr>;
  } || requires {
    {
      I::zeroi
    }
    -> std::convertible_to<typename I::iptr>;
  });
/// Takes only `I`.  Its field's type is the section inductive, so its
/// dependence on Params is never written down.
template <typename CraneInst, typename I, typename ptr, typename iptr>
concept ToDvalueBase = requires {
  {
    CraneInst::tdb(std::declval<I>())
  } -> std::convertible_to<Dvalue_base<ptr, iptr>>;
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
};

/// Declared in the section, so discharge parameterises it by ptr and
/// iptr.  This is what carries Params into the class below.
template <typename ptr, typename iptr> struct Dvalue_base {
  // TYPES
  struct DVALUE_Pointer {
    ptr a0;
  };

  struct DVALUE_Iptr {
    iptr a0;
  };

  using variant_t = std::variant<DVALUE_Pointer, DVALUE_Iptr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Dvalue_base() {}

  explicit Dvalue_base(DVALUE_Pointer _v) : v_(std::move(_v)) {}

  explicit Dvalue_base(DVALUE_Iptr _v) : v_(std::move(_v)) {}

  template <typename CraneU0, typename CraneU1>
  Dvalue_base(const Dvalue_base<CraneU0, CraneU1> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<
                  typename Dvalue_base<CraneU0, CraneU1>::DVALUE_Pointer>(
                  _other.v())) {
            const auto &[a0] = std::get<
                typename Dvalue_base<CraneU0, CraneU1>::DVALUE_Pointer>(
                _other.v());
            return DVALUE_Pointer{[&]() -> ptr {
              if constexpr (crane_convertible<ptr, const CraneU0 &>) {
                return crane_convert<ptr>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] =
                std::get<typename Dvalue_base<CraneU0, CraneU1>::DVALUE_Iptr>(
                    _other.v());
            return DVALUE_Iptr{[&]() -> iptr {
              if constexpr (crane_convertible<iptr, const CraneU1 &>) {
                return crane_convert<iptr>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Dvalue_base<ptr, iptr> dvalue_pointer(ptr a0) {
    return Dvalue_base<ptr, iptr>(DVALUE_Pointer{std::move(a0)});
  }

  static Dvalue_base<ptr, iptr> dvalue_iptr(iptr a0) {
    return Dvalue_base<ptr, iptr>(DVALUE_Iptr{std::move(a0)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// @tparam _tcI0 instance of class ToDvalueBase
/// @tparam _tcI1 instance of class Params
/// @tparam _tcI2 instance of class Params
template <typename _tcI0, Params _tcI1, Params _tcI2, typename T1>
  requires ToDvalueBase<_tcI0, T1, typename _tcI1::ptr, typename _tcI1::iptr>
Dvalue_base<typename _tcI1::ptr, typename _tcI1::iptr> to_base(const T1 &x) {
  return _tcI0::tdb(x);
}

struct natParams {
  using ptr = Nat;
  using iptr = Nat;

  static Nat nullp() { return Nat::o(); }

  static Nat zeroi() { return Nat::o(); }
};

static_assert(Params<natParams>);

struct natToBase {
  static Dvalue_base<typename natParams::ptr, typename natParams::iptr>
  tdb(Nat n) {
    return Dvalue_base<typename natParams::ptr,
                       typename natParams::iptr>::dvalue_iptr(std::move(n));
  }
};

static_assert(ToDvalueBase<natToBase, Nat, typename natParams::ptr,
                           typename natParams::iptr>);

struct ClassFieldTypeViaSectionInductive {
  static inline const Dvalue_base<typename natParams::ptr,
                                  typename natParams::iptr> run =
      to_base<natToBase, natParams, natParams, Nat>(
          Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))))));
};
