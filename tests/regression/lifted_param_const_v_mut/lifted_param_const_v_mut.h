#pragma once
/// @file
/// A lifted helper declares its parameters `const T` by value, and a match on
/// one of them treats it as owned.
///
/// `body` is polymorphic in a type of its own (`B`), so it is lifted to a
/// top-level template, `_den_body`. Its parameters come out as
/// `const Dvalue<...> u` -- a const value -- while the match on `u` is marked
/// owned, so it is taken apart through `u.v_mut()`:
///
/// error: 'this' argument to member function 'v_mut' has type 'const
/// Dvalue\<...\>', but function is not marked const
///
/// Reduced from Vellvm's `putchar_denotation` (Semantics/Libraries.v:60), whose
/// `putchar_body` is lifted to `_putchar_denotation_putchar_body`; the same
/// error appears twice in the install \#16 residue.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

using ptr = crane::obj;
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

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    A a0;
  };

  struct Inr {
    B a0;
  };

  using variant_t = std::variant<Inl, Inr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum() {}

  explicit Sum(Inl _v) : v_(std::move(_v)) {}

  explicit Sum(Inr _v) : v_(std::move(_v)) {}

  template <typename CraneU0, typename CraneU1>
  Sum(const Sum<CraneU0, CraneU1> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Sum<CraneU0, CraneU1>::Inl>(
                  _other.v())) {
            const auto &[a0] =
                std::get<typename Sum<CraneU0, CraneU1>::Inl>(_other.v());
            return Inl{[&]() -> A {
              if constexpr (crane_convertible<A, const CraneU0 &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] =
                std::get<typename Sum<CraneU0, CraneU1>::Inr>(_other.v());
            return Inr{[&]() -> B {
              if constexpr (crane_convertible<B, const CraneU1 &>) {
                return crane_convert<B>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
          }
        }()) {}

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
};

struct Datatypes {
  template <typename A, typename B, typename F0>
  static std::optional<B> option_map(F0 &&f, const std::optional<A> &o);
};

template <typename ptr> struct Dvalue_base {
  // TYPES
  struct DVALUE_Pointer {
    ptr a0;
  };

  struct DVALUE_I {
    Nat a0;
    Nat a1;
  };

  using variant_t = std::variant<DVALUE_Pointer, DVALUE_I>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Dvalue_base() {}

  explicit Dvalue_base(DVALUE_Pointer _v) : v_(std::move(_v)) {}

  explicit Dvalue_base(DVALUE_I _v) : v_(std::move(_v)) {}

  template <typename CraneU>
  Dvalue_base(const Dvalue_base<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<
                  typename Dvalue_base<CraneU>::DVALUE_Pointer>(_other.v())) {
            const auto &[a0] =
                std::get<typename Dvalue_base<CraneU>::DVALUE_Pointer>(
                    _other.v());
            return DVALUE_Pointer{[&]() -> ptr {
              if constexpr (crane_convertible<ptr, const CraneU &>) {
                return crane_convert<ptr>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0, a1] =
                std::get<typename Dvalue_base<CraneU>::DVALUE_I>(_other.v());
            return DVALUE_I{a0, a1};
          }
        }()) {}

  static Dvalue_base<ptr> dvalue_pointer(ptr a0) {
    return Dvalue_base<ptr>(DVALUE_Pointer{std::move(a0)});
  }

  static Dvalue_base<ptr> dvalue_i(Nat a0, Nat a1) {
    return Dvalue_base<ptr>(DVALUE_I{std::move(a0), std::move(a1)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

template <typename ptr> struct Dvalue {
  // TYPES
  struct DVALUE_Base {
    Dvalue_base<ptr> a0;
  };

  struct DVALUE_Struct {
    std::shared_ptr<List<Dvalue<ptr>>> a0;
  };

  using variant_t = std::variant<DVALUE_Base, DVALUE_Struct>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Dvalue() {}

  explicit Dvalue(DVALUE_Base _v) : v_(std::move(_v)) {}

  explicit Dvalue(DVALUE_Struct _v) : v_(std::move(_v)) {}

  template <typename CraneU>
  Dvalue(const Dvalue<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Dvalue<CraneU>::DVALUE_Base>(
                  _other.v())) {
            const auto &[a0] =
                std::get<typename Dvalue<CraneU>::DVALUE_Base>(_other.v());
            return DVALUE_Base{crane_convert<Dvalue_base<ptr>>(a0)};
          } else {
            const auto &[a0] =
                std::get<typename Dvalue<CraneU>::DVALUE_Struct>(_other.v());
            return DVALUE_Struct{a0 ? std::make_shared<List<Dvalue<ptr>>>(
                                          crane_convert<List<Dvalue<ptr>>>(*a0))
                                    : nullptr};
          }
        }()) {}

  static Dvalue<ptr> DVALUE_Base_(Dvalue_base<ptr> a0) {
    return Dvalue<ptr>(DVALUE_Base{std::move(a0)});
  }

  static Dvalue<ptr> dvalue_struct(List<Dvalue<ptr>> a0);

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  template <Params ParamsI> Nat show_dvalue() const;
};

template <Params ParamsI, typename T1>
std::optional<std::pair<T1, Dvalue<typename ParamsI::ptr>>>
den_crane_body(const T1 tag, const Dvalue<typename ParamsI::ptr> u) {
  if (std::holds_alternative<
          typename Dvalue<typename ParamsI::ptr>::DVALUE_Base>(u.v())) {
    const auto &[d] =
        std::get<typename Dvalue<typename ParamsI::ptr>::DVALUE_Base>(u.v());
    if (std::holds_alternative<
            typename Dvalue_base<typename ParamsI::ptr>::DVALUE_Pointer>(d.v())) {
      if (u.template show_dvalue<ParamsI>().eqb(Nat::o())) {
        return std::optional<std::pair<T1, Dvalue<typename ParamsI::ptr>>>();
      }
      return std::make_optional<std::pair<T1, Dvalue<typename ParamsI::ptr>>>(
          std::make_pair(tag, u));
    } else {
      const auto &[sz, x0] = std::get<
          typename Dvalue_base<typename ParamsI::ptr>::DVALUE_I>(d.v());
      if (sz.eqb(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))))))))))))))))))))))))))))))) {
        return std::make_optional<std::pair<T1, Dvalue<typename ParamsI::ptr>>>(
            std::make_pair(
                tag, Dvalue<typename ParamsI::ptr>::DVALUE_Base_(
                         Dvalue_base<typename ParamsI::ptr>::dvalue_i(
                             Nat::s(Nat::s(Nat::s(Nat::s(
                                 Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))))),
                             x0))));
      }
      return std::optional<std::pair<T1, Dvalue<typename ParamsI::ptr>>>();
    }
  } else {
    if (u.template show_dvalue<ParamsI>().eqb(Nat::o())) {
      return std::optional<std::pair<T1, Dvalue<typename ParamsI::ptr>>>();
    }
    return std::make_optional<std::pair<T1, Dvalue<typename ParamsI::ptr>>>(
        std::make_pair(tag, u));
  }
}

template <Params ParamsI>
std::optional<Sum<Nat, Dvalue<typename ParamsI::ptr>>>
den(const List<Dvalue<typename ParamsI::ptr>> &x) {
  if (std::holds_alternative<typename List<Dvalue<typename ParamsI::ptr>>::Nil>(
          x.v())) {
    return std::optional<Sum<Nat, Dvalue<typename ParamsI::ptr>>>();
  } else {
    const auto &[c, l] =
        std::get<typename List<Dvalue<typename ParamsI::ptr>>::Cons>(x.v());
    const List<Dvalue<typename ParamsI::ptr>> &l_value = *l;
    if (std::holds_alternative<
            typename List<Dvalue<typename ParamsI::ptr>>::Nil>(l_value.v())) {
      return Datatypes::option_map<
          std::pair<Nat, Dvalue<typename ParamsI::ptr>>,
          Sum<Nat, Dvalue<typename ParamsI::ptr>>>(
          [](const std::pair<Nat, Dvalue<typename ParamsI::ptr>> &p) {
            return Sum<Nat, Dvalue<typename ParamsI::ptr>>::inr(p.second);
          },
          den_crane_body<ParamsI>(Nat::o(), c));
    } else {
      return std::optional<Sum<Nat, Dvalue<typename ParamsI::ptr>>>();
    }
  }
}

struct natParams {
  using ptr = Nat;
  using iptr = Nat;

  static Nat nullp() { return Nat::o(); }

  static Nat zeroi() { return Nat::o(); }
};

static_assert(Params<natParams>);

struct LiftedParamConstVMut {
  static inline const std::optional<Sum<Nat, Dvalue<natParams::ptr>>> run = den<
      natParams>(List<Dvalue<Nat>>::cons(Dvalue<Nat>::DVALUE_Base_(Dvalue_base<Nat>::dvalue_i(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))))))))))))))))))))))))))))), Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))))), List<Dvalue<Nat>>::nil()));
};

template <typename A, typename B, typename F0>
std::optional<B> Datatypes::option_map(F0 &&f, const std::optional<A> &o) {
  if (o.has_value()) {
    const A &a = *o;
    return std::make_optional<B>(f(a));
  }
  return std::optional<B>();
}

template <typename ptr>
Dvalue<ptr> Dvalue<ptr>::dvalue_struct(List<Dvalue<ptr>> a0) {
  return Dvalue<ptr>(
      DVALUE_Struct{std::make_shared<List<Dvalue<ptr>>>(std::move(a0))});
}

template <typename ptr>
template <Params ParamsI> Nat Dvalue<ptr>::show_dvalue() const {
  if (std::holds_alternative<typename Dvalue<ptr>::DVALUE_Base>(this->v())) {
    return Nat::o();
  } else {
    return Nat::s(Nat::o());
  }
}
