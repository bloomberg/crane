#pragma once
/// @file
/// Crane bug: the self-call of a `cofix` whose result index occurs only in
/// its return type is emitted without template arguments, so C++ cannot
/// deduce them.
///
/// This is <tt>ITree\.subst</tt>'s shape (`cofix _subst (u : itree E T) : itree
/// E U`),
/// which every <tt>ITree\.bind</tt> and <tt>ITree\.iter</tt> goes through. Here
/// the Vis
/// case is routed through a parameter so that the only defect exercised is
/// the self-call (see vis_cont_type for the Vis continuation).
///
/// Observed:
/// template \<typename T1, typename T2, typename T3, ...\>
/// static tree\<T1, T3\> subst(F0 \&\&k, F1 \&\&kv, tree\<T1, T2\> u) {
/// ... treeF\<T1, T3, tree\<T1, T3\>\>::tauf(subst(k, kv, t2)) ...
/// Diagnostic:
/// error: no matching function for call to 'subst'
/// Hand-writing <tt>subst\<T1, T2, T3\>(\.\.\.)</tt> at the self-call fixes it
/// (checked
/// on the extracted ITree library itself, where a countdown via ITree.iter
/// then runs correctly).
///
/// Reduced from Vellvm's vanilla-ITree extraction (src/crane/Extract.v with
/// Mapping.Std only), via the ITree library's <tt>ITree\.subst</tt>.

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

struct CofixSelfCallTargs {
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
  static tree<T1, T3>
  subst(const std::type_identity_t<crane::fn<tree<T1, T3>(T2)>> &k,
        const std::type_identity_t<crane::fn<tree<T1, T3>(tree<T1, T2>)>> &kv,
        const tree<T1, T2> &u) {
    auto &&_sv = observe<T1, T2>(u);
    if (std::holds_alternative<typename treeF<T1, T2, tree<T1, T2>>::RetF>(
            _sv.v())) {
      const auto &[r0] =
          std::get<typename treeF<T1, T2, tree<T1, T2>>::RetF>(_sv.v());
      return k(r0);
    } else if (
        std::holds_alternative<typename treeF<T1, T2, tree<T1, T2>>::TauF>(
            _sv.v())) {
      const auto &[t2] =
          std::get<typename treeF<T1, T2, tree<T1, T2>>::TauF>(_sv.v());
      return tree<T1, T3>::lazy_(
          [=, k = k, kv = kv]() mutable -> typename tree<T1,
                                                         T3>::Go {
            return {
                treeF<T1, T3, tree<T1, T3>>::tauf(subst<T1, T2, T3>(k, kv,
                                                                    t2))};
          });
    } else {
      return kv(u);
    }
  }

  static inline const tree<noE, Nat> t0 =
      tree<noE, Nat>::go(
          treeF<noE, Nat, tree<noE, Nat>>::tauf(tree<noE, Nat>::go(
              treeF<noE, Nat, tree<noE, Nat>>::tauf(
                  tree<noE, Nat>::go(treeF<noE, Nat, tree<noE, Nat>>::retf(
                      Nat::s(Nat::s(Nat::o()))))))));
  static inline const tree<noE, Nat> t1 = subst<noE, Nat, Nat>(
      [](const Nat &n) {
        return tree<noE, Nat>::go(
            treeF<noE, Nat, tree<noE, Nat>>::retf(Nat::s(n)));
      },
      [](tree<noE, Nat> u) { return u; },
      t0);
  static inline const bool is_three = []() -> bool {
    auto _cs = run(Nat::s(Nat::s(Nat::s(
        Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))))))),
                   t1);
    if (_cs.has_value()) {
      const Nat &n = *_cs;
      return n.eqb(Nat::s(Nat::s(Nat::s(Nat::o()))));
    } else {
      return false;
    }
  }();
};
