#pragma once
/// @file
/// Crane bug: at `E := void1` (a logical family, erased since 0db93f5fe),
/// a constructor inside an anonymous function passed to a polymorphic
/// function has its *result* type's components erased too.
///
/// Observed (`step` below):
/// return apply_step\<std::any, std::pair\<Nat, Nat\>, Nat\>(
/// [](std::pair\<Nat, Nat\> pat) { ...
/// return tree\<std::any, Sum\<std::pair\<std::any, std::any\>, std::any\>\>::
/// go(treeF\<std::any, Sum\<std::pair\<Nat, Nat\>, Nat\>, ...\>::retf(...));
/// The outer <tt>tree\<\.\.\.\></tt> should be `tree<std::any,
/// Sum<std::pair<Nat, Nat>, Nat>>`;
/// only the family is logical, `(nat * nat) + nat` is not.  Diagnostics:
/// error: no matching conversion for functional-style cast from
/// 'const std::function\<tree\<std::any, Sum\<std::pair\<Nat, Nat\>, Nat\>\>
/// (std::any)\>'
/// to 'std::function\<tree\<std::any, Sum\<std::pair\<std::any, std::any\>,
/// std::any\>\> (std::any)\>'
/// error: no viable conversion from returned value of type
/// 'tree\<<tt>\.\.\.</tt>, Sum\<pair\<std::any, std::any\>, std::any\>\>' to
/// function
/// return type 'tree\<<tt>\.\.\.</tt>, Sum\<pair\<Nat, Nat\>, Nat\>\>'
///
/// Control: the identical file at a local empty family
/// (<tt>Variant noE : Type -\> Type := \.</tt>) instead of `void1` compiles.
///
/// Reduced from the extracted ITree library: an <tt>ITree\.iter</tt> countdown
/// over
/// `void1` (Vellvm's top level is `itree void1 bool`) gives exactly this for
/// the step lambda <tt>fun '(k, acc) =\> \.\.\. Ret (inr acc) \.\.\.</tt>.

#include "crane_fn.h"
#include "fn.h"
#include "lazy.h"
#include "obj.h"
#include <atomic>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;
template <typename A, typename B> struct Sum;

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

struct Void1LambdaResultErased {
  template <typename E, typename R, typename T> struct treeF {
    // TYPES
    struct RetF {
      R r;
    };

    struct TauF {
      T t;
    };

    struct VisF {
      E x;
      crane::fn<T(crane::obj)> e;
    };

    using variant_t = std::variant<RetF, TauF, VisF>;
    using crane_family_tag = void;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    treeF() {}

    explicit treeF(RetF _v) : v_(std::move(_v)) {}

    explicit treeF(TauF _v) : v_(std::move(_v)) {}

    explicit treeF(VisF _v) : v_(std::move(_v)) {}

    template <typename CraneU0, typename CraneU1, typename CraneU2>
    treeF(const treeF<CraneU0, CraneU1, CraneU2> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<
                    typename treeF<CraneU0, CraneU1, CraneU2>::RetF>(_other.v())) {
              const auto &[r] =
                  std::get<typename treeF<CraneU0, CraneU1, CraneU2>::RetF>(
                      _other.v());
              return RetF{[&]() -> R {
                if constexpr (crane_convertible<R, const CraneU1 &>) {
                  return crane_convert<R>(r);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else if (std::holds_alternative<
                           typename treeF<CraneU0, CraneU1, CraneU2>::TauF>(
                           _other.v())) {
              const auto &[t] =
                  std::get<typename treeF<CraneU0, CraneU1, CraneU2>::TauF>(
                      _other.v());
              return TauF{[&]() -> T {
                if constexpr (crane_convertible<T, const CraneU2 &>) {
                  return crane_convert<T>(t);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else {
              const auto &[x, e] =
                  std::get<typename treeF<CraneU0, CraneU1, CraneU2>::VisF>(
                      _other.v());
              return VisF{
                  [&]() -> E {
                    if constexpr (crane_convertible<E, const CraneU0 &>) {
                      return crane_convert<E>(x);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  crane_convert<crane::fn<T(crane::obj)>>(e)};
            }
          }()) {}

    static treeF<E, R, T> retf(R r) {
      return treeF<E, R, T>(RetF{std::move(r)});
    }

    static treeF<E, R, T> tauf(T t) {
      return treeF<E, R, T>(TauF{std::move(t)});
    }

    static treeF<E, R, T> visf(E x, crane::fn<T(crane::obj)> e) {
      return treeF<E, R, T>(VisF{std::move(x), std::move(e)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename E, typename R> struct tree {
    // TYPES
    template <typename CraneS0 = tree<E, R>> struct Go_ {
      treeF<E, R, CraneS0> observe;
    };

    using Go = Go_<>;
    using variant_t = std::variant<Go>;
    using crane_family_tag = void;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Go _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    template <typename CraneU0, typename CraneU1>
    tree(const tree<CraneU0, CraneU1> &_other)
        : lazy_v_(crane::lazy<variant_t>::converted_from(
        _other.lazy_cell(), [=]() -> variant_t {
          const auto &[observe] =
              std::get<typename tree<CraneU0, CraneU1>::Go>(_other.v());
          return Go{crane_convert<treeF<E, R, tree<E, R>>>(observe)};
        })) {}

    explicit tree(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static tree<E, R> go(treeF<E, R, tree<E, R>> observe) {
      return tree<E, R>(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<0>, std::move(observe)));
    }

    explicit tree(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

    template <typename F> static tree<E, R> lazy_(F &&thunk) {
      return tree<E, R>(
          crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  template <typename T1, typename T2>
  static treeF<T1, T2, tree<T1, T2>> observe(const tree<T1, T2> &t) {
    const auto &[observe1] = std::get<typename tree<T1, T2>::Go>(t.v());
    return observe1;
  }

  struct noE {
    noE() = delete;
  };

  static std::optional<Nat> run(const Nat &fuel, const tree<noE, Nat> &t);

  template <typename T1, typename T2, typename T3>
  static tree<T1, Sum<T2, T3>> apply_step(
      const std::type_identity_t<crane::fn<tree<T1, Sum<T2, T3>>(T2)>> &f,
      const T2 &x0_) {
    return f(x0_);
  }

  static tree<crane::obj, Sum<std::pair<Nat, Nat>, Nat>>
  step(const std::pair<Nat, Nat> &p);
  static Nat first(const std::pair<Nat, Nat> &p);
  static inline const bool is_three =
      first(std::make_pair(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))),
                           Nat::o()))
          .eqb(Nat::s(Nat::s(Nat::s(Nat::o()))));
};
