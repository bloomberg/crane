#pragma once
/// @file
/// An expression whose type is an application of a higher-kinded class field
/// is cast to the {e concept}, which is not a type.
///
/// {v
/// template \<MMP _tcI0\> memM\<typename _tcI0::PROV::provenance\> allocate() {
/// return mbind\<_tcI0, typename _tcI0::mm_state::state,
/// typename _tcI0::PROV::provenance\>(
/// std::any_cast\<MMP\>(_tcI0::get_state()),
/// ...
/// std::any_cast\<MMP\>(_tcI0::mk_prov(_tcI0::fresh_ptr(s))));
/// v}
///
/// {v
/// error: no matching function for call to 'any_cast'
/// v}
///
/// The cast node holds `Tglob (MMP, [], [])` --- the class reference itself,
/// at no arguments, used as a type.  Probed at the printer, so that is what
/// the AST says and not an inference from the text.
///
/// Both casts sit where the expected type is an application of memM, the
/// class's `Type -> Type` field: `memM state` at the first, and the domain of
/// a mret instantiated at `memM provenance` at the second.  Every {e other}
/// position in the same function resolves correctly ---
/// `typename _tcI0::PROV::provenance`, `typename _tcI0::mm_state::state` ---
/// so the resolution machinery is working and this is not a missing
/// resolution.  Something upstream of the cast records the class where it
/// should record the field application.
///
/// {b What this file was written for, and does not show.}  It was built to
/// reduce the Vellvm session's unified §174/§192 account: that an associated
/// type erases exactly when its spelling is a free name at the point of
/// printing, so a concept and an instance struct erase {e complementary}
/// arguments of the same application.  At this size the concept is spelled
/// correctly throughout --- `typename I::PTR::ptr`,
/// `typename I::mm_state::state` --- and no complementary erasure appears.
/// The three file-scope `using ptr = std::any;` aliases are emitted, but
/// nothing in this file resolves to them.
///
/// So the §174 shape needs something this reduction does not have, and the
/// account is neither confirmed nor refuted here.  What the file does hold is
/// the defect above, which is real, small, and separate.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <utility>
#include <variant>

struct Nat;
struct natPtr;
struct natProv;
struct natState;
struct natMMP;
using ptr = crane::obj;
using provenance = crane::obj;
using state = crane::obj;
template <typename x = void> using memM = crane::obj;
template <typename I>
concept PtrC = requires {
  typename I::ptr;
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
});
template <typename I>
concept ProvC = requires {
  typename I::provenance;
} && (requires {
  {
    I::noprov()
  }
  -> std::convertible_to<typename I::provenance>;
} || requires {
  {
    I::noprov
  }
  -> std::convertible_to<typename I::provenance>;
});
template <typename I>
concept StateC = requires {
  typename I::state;
} && (requires {
  {
    I::init()
  }
  -> std::convertible_to<typename I::state>;
} || requires {
  {
    I::init
  }
  -> std::convertible_to<typename I::state>;
});
template <typename I, typename ptr, typename provenance, typename state>
concept MMP = requires {
  typename I::PTR;
  typename I::PROV;
  typename I::mm_state;
  { I::mret(std::declval<crane::obj>()) } -> std::convertible_to<crane::obj>;
  {
    I::mbind(std::declval<crane::obj>(),
             std::declval<crane::fn<crane::obj(crane::obj)>>())
  } -> std::convertible_to<crane::obj>;
  { I::get_state() } -> std::convertible_to<crane::obj>;
  {
    I::mk_prov(std::declval<typename I::PTR::ptr>())
  } -> std::convertible_to<typename I::PROV::provenance>;
  {
    I::fresh_ptr(std::declval<typename I::mm_state::state>())
  } -> std::convertible_to<typename I::PTR::ptr>;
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

/// @tparam _tcI0 instance of class MMP
template <typename _tcI0, typename T1>
  requires MMP<_tcI0, typename _tcI0::PTR::ptr,
               typename _tcI0::PROV::provenance,
               typename _tcI0::mm_state::state>
memM<T1> mret(const T1 &x) {
  return _tcI0::mret(x);
}

/// @tparam _tcI0 instance of class MMP
template <typename _tcI0, typename T1 = void, typename T2 = void, typename F1>
  requires MMP<_tcI0, typename _tcI0::PTR::ptr,
               typename _tcI0::PROV::provenance,
               typename _tcI0::mm_state::state>
memM<T2> mbind(memM<crane::obj> x, F1 &&x0) {
  return _tcI0::mbind(std::move(x), crane_erase_fn<crane::obj>(x0));
}

/// @tparam _tcI0 instance of class MMP
template <typename _tcI0>
  requires MMP<_tcI0, typename _tcI0::PTR::ptr,
               typename _tcI0::PROV::provenance,
               typename _tcI0::mm_state::state>
memM<typename _tcI0::PROV::provenance> allocate() {
  return mbind<_tcI0, typename _tcI0::mm_state::state,
               typename _tcI0::PROV::provenance>(
      _tcI0::get_state(), [=](const typename _tcI0::mm_state::state &s) {
        return mret<_tcI0, typename _tcI0::PROV::provenance>(
            _tcI0::mk_prov(_tcI0::fresh_ptr(s)));
      });
}

struct natPtr {
  using ptr = Nat;

  static Nat nullp() { return Nat::o(); }
};

static_assert(PtrC<natPtr>);

struct natProv {
  using provenance = Nat;

  static Nat noprov() { return Nat::o(); }
};

static_assert(ProvC<natProv>);

struct natState {
  using state = Nat;

  static Nat init() { return Nat::o(); }
};

static_assert(StateC<natState>);

struct natMMP {
  using PTR = natPtr;
  using PROV = natProv;
  using mm_state = natState;
  using ptr = typename PTR::ptr;
  using provenance = typename PROV::provenance;
  using state = typename mm_state::state;

  static crane::obj mret(crane::obj a) { return a; }

  static crane::obj mbind(crane::obj m, crane::fn<crane::obj(crane::obj)> k) {
    return k(m);
  }

  static crane::obj get_state() {
    return Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))));
  }

  static provenance mk_prov(ptr p) { return Nat::s(std::move(p)); }

  static ptr fresh_ptr(state s) { return s; }
};

static_assert(MMP<natMMP, ptr, provenance, state>);

struct HkClassFieldResultCastToConcept {
  static inline const Nat run = crane::any_cast<Nat>(allocate<natMMP>());
};
