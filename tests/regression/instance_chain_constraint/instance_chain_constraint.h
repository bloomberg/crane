#pragma once
/// @file
/// Crane bug: an instance over a chain of class instances
/// (`overlaps_ptoi {P : Provenance} {A : @Pointer P} {Pi : @PI P A}`) is
/// constrained with the class's *type field* unresolved, so the constraint
/// fails at any concrete instance.
///
/// Observed (post-unapplied_subevent_handler install): template \<Provenance
/// _tcI0, Pointer _tcI1, typename _tcI2\> requires PI\<_tcI2, ptr\> // `ptr` =
/// file-scope std::any fallback struct overlaps_ptoi { ... }; The constraint
/// should read `PI<_tcI2, typename _tcI1::ptr>`. Diagnostic at the use: error:
/// constraints not satisfied for class template 'overlaps_ptoi'
/// `with _tcI0 = provNat, _tcI1 = ptrNat, _tcI2 = piNat` (Vellvm: "because
/// 'I::ptr_to_int(std::declval\<ptr\>())' would be invalid: no viable
/// conversion from 'std::any' to 'typename PointerV\<IPZ\>::ptr'")
///
/// Reduced from Vellvm, `Semantics/Interfaces/Pointer.v:84`
/// (`Instance overlaps_ptoi {P : Provenance} {A : @Pointer P} {PI : @PI P A} : @Overlaps P A`),
/// used by `Memory1::memcpy`'s `no_overlap`
/// (`requires Pointer<_tcI1, prov> && PI<_tcI2, ptr, prov>`).

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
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

  bool leb(const Nat &m) const {
    // Tail recursion as a loop.
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        return true;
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

  /// Truncated subtraction: `n-m` is `0` if `n<=m`
  Nat sub(const Nat &m) const {
    // Tail recursion as a loop.
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        return *cur;
      } else {
        const auto &[k] = std::get<Nat::S>(_sv.v());
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return *cur;
        } else {
          const auto &[l] = std::get<Nat::S>(cur_m->v());
          cur = k.get();
          cur_m = l.get();
        }
      }
    }
  }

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

template <typename I>
concept Provenance = requires {
  typename I::prov;
} && (requires {
  {
    I::wildcard()
  }
  -> std::convertible_to<typename I::prov>;
} || requires {
  {
    I::wildcard
  }
  -> std::convertible_to<typename I::prov>;
});
template <typename I>
concept Pointer = requires {
  typename I::ptr;
} && (requires {
  {
    I::null()
  }
  -> std::convertible_to<typename I::ptr>;
} || requires {
  {
    I::null
  }
  -> std::convertible_to<typename I::ptr>;
});
template <typename I, typename ptr>
concept PI = requires {
  { I::ptr_to_int(std::declval<ptr>()) } -> std::convertible_to<Nat>;
};
template <typename I, typename ptr>
concept Overlaps = requires {
  {
    I::overlaps(std::declval<ptr>(), std::declval<Nat>(), std::declval<ptr>(),
                std::declval<Nat>())
  } -> std::convertible_to<bool>;
};

struct InstanceChainConstraint {
  using prov = crane::obj;
  using ptr = crane::obj;

  template <Provenance ProvenanceI, Pointer PointerI, typename PII>
    requires PI<PII, typename PointerI::ptr>
  struct overlaps_ptoi {
    using prov = typename ProvenanceI::prov;
    using ptr = typename PointerI::ptr;

    static bool overlaps(typename PointerI::ptr a1, Nat sz1,
                         typename PointerI::ptr a2, Nat sz2) {
      Nat s1 = PII::ptr_to_int(std::move(a1));
      Nat s2 = PII::ptr_to_int(std::move(a2));
      return s1.leb(s2.add(std::move(sz2)).sub(Nat::s(Nat::o()))) &&
             s2.leb(s1.add(std::move(sz1)).sub(Nat::s(Nat::o())));
    }
  };

  struct provNat {
    using prov = Nat;

    static Nat wildcard() { return Nat::o(); }
  };

  static_assert(Provenance<provNat>);

  struct ptrNat {
    using ptr = Nat;

    static Nat null() { return Nat::o(); }
  };

  static_assert(Pointer<ptrNat>);

  struct piNat {
    static Nat ptr_to_int(ptrNat::ptr p) { return p; }
  };

  static_assert(PI<piNat, ptrNat::ptr>);
  static bool no_overlap(const Nat &a1, const Nat &sz1, const Nat &a2,
                         const Nat &sz2);
  static inline const bool is_ok =
      no_overlap(Nat::o(), Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))),
                 Nat::s(Nat::s(
                     Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))))),
                 Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))) &&
      !no_overlap(Nat::o(), Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))),
                  Nat::s(Nat::s(Nat::o())),
                  Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))));
};
