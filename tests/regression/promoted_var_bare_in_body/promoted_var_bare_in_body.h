#pragma once
/// @file
/// A promoted variable resolved in a signature but left bare in the body.
///
/// Inside a function whose only template parameter is the Params instance,
/// the signature spells `typename _tcI0::iptr` -- resolved against the
/// instance -- while the body spells the same variable as the bare iptr,
/// which at namespace scope is the file-scope `using iptr = std::any;`.
/// So the lambda's binder and the value it builds are at `std::any`, and
/// neither converts to the type the signature promised.
///
/// Reported by the Vellvm-side session at install \#16, in
/// `DynamicValues::ToDvalue_Int` / `ToDvalue_iptr`: the return type is
/// <tt>ToDvalueBase\<typename _tcI0::PTR::ptr, typename _tcI0::IPTR::iptr,
/// \.\.\.\></tt>
/// and the body returns `Dvalue_base<ptr, iptr>::dvalue_i(sz, x)`.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;
template <typename ptr, typename iptr> struct Dvalue_base;
template <typename ptr, typename iptr, typename I> struct ToDvalueBase;
struct natParams;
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

template <typename ptr, typename iptr, typename I> struct ToDvalueBase {
  crane::fn<Dvalue_base<ptr, iptr>(I)> tdb;

  // ACCESSORS
  template <typename CraneU> operator ToDvalueBase<ptr, iptr, CraneU>() const {
    return {crane_convert<crane::fn<Dvalue_base<ptr, iptr>(CraneU)>>(tdb)};
  }
};

/// Takes an argument, so it is a function returning the class as a value
/// rather than an instance; its body builds a dvalue_base and binds an
/// iptr.
///
/// @tparam _tcI0 instance of class Params
template <Params _tcI0>
ToDvalueBase<typename _tcI0::ptr, typename _tcI0::iptr, typename _tcI0::iptr>
to_iptr(const typename _tcI0::iptr &) {
  return ToDvalueBase<typename _tcI0::ptr, typename _tcI0::iptr,
                      typename _tcI0::iptr>{[](const typename _tcI0::iptr &x) {
    return Dvalue_base<typename _tcI0::ptr, typename _tcI0::iptr>::dvalue_iptr(
        x);
  }};
}

struct natParams {
  using ptr = Nat;
  using iptr = Nat;

  static Nat nullp() { return Nat::o(); }

  static Nat zeroi() { return Nat::o(); }
};

static_assert(Params<natParams>);

struct PromotedVarBareInBody {
  static inline const Dvalue_base<typename natParams::ptr,
                                  typename natParams::iptr> run =
      to_iptr<natParams>(Nat::o()).tdb(
          Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))))));
};
