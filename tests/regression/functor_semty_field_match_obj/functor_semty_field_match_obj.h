#pragma once
/// @file
/// From qedb's verified SQL parser: an inductive in a functor whose field has
/// the parameter's type `nt_semty x` is stored as a `crane::obj` in the
/// functor's struct, while the application `R := P D` names the field's type
/// (`D.nt_semty x`, `option (value x)`). A branch reads the field out of the
/// box at the canonical erased shape, and a constructor boxes its argument at
/// that shape: an option, a generated inductive, and a parameterised
/// inductive's field are all matched correctly.

#include "crane_fn.h"
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

template <typename M>
concept T = requires {
  typename M::nt;
  typename M::nt_semty;
};

template <T D> struct P {
  struct result {
    // TYPES
    struct Unique {
      crane::obj v_0;
    };

    struct Rej {};

    using variant_t = std::variant<Unique, Rej>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    result() {}

    explicit result(Unique _v) : v_(std::move(_v)) {}

    explicit result(Rej _v) : v_(_v) {}

    static result unique(crane::obj v_0) {
      return result(Unique{std::move(v_0)});
    }

    static result rej() { return result(Rej{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename F>
  static T1 result_rect(typename D::nt, F &&unique0, T1 rej0, const result &r) {
    if (std::holds_alternative<typename result::Rej>(r.v())) {
      return rej0;
    }
    const auto &[v] = std::get<typename result::Unique>(r.v());
    return crane_call_erased(unique0, v);
  }

  template <typename T1, typename F>
  static T1 result_rec(typename D::nt _x, F &&unique0, T1 rej0,
                       const result &r) {
    return result_rect<T1>(std::move(_x), unique0, std::move(rej0), r);
  }

  template <typename A> struct tagged {
    // TYPES
    struct Tag {
      A a;
      crane::obj v_1;
    };

    struct Untag {};

    using variant_t = std::variant<Tag, Untag>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tagged() {}

    explicit tagged(Tag _v) : v_(std::move(_v)) {}

    explicit tagged(Untag _v) : v_(_v) {}

    template <typename U>
      requires crane_convertible<A, const U &>
    tagged(const tagged<U> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename tagged<U>::Tag>(_other.v())) {
              const auto &[a, v_1] =
                  std::get<typename tagged<U>::Tag>(_other.v());
              return Tag{
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const U &>) {
                      return crane_convert<A>(a);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  v_1};
            } else {
              return Untag{};
            }
          }()) {}

    static tagged<A> tag(A a, crane::obj v_1) {
      return tagged<A>(Tag{std::move(a), std::move(v_1)});
    }

    static tagged<A> untag() { return tagged<A>(Untag{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename T2, typename F>
  static T2 tagged_rect(typename D::nt, F &&tag0, T2 untag0,
                        const tagged<T1> &t) {
    if (std::holds_alternative<typename tagged<T1>::Untag>(t.v())) {
      return untag0;
    }
    const auto &[a, v] = std::get<typename tagged<T1>::Tag>(t.v());
    return crane_call_erased(tag0, a, v);
  }

  template <typename T1, typename T2, typename F>
  static T2 tagged_rec(typename D::nt _x, F &&tag0, T2 untag0,
                       const tagged<T1> &t) {
    return tagged_rect<T1, T2>(std::move(_x), tag0, std::move(untag0), t);
  }
};

struct FunctorSemtyFieldMatchObj {
  enum class Sym { A, B };

  template <typename P> static P sym_rect(P a, P b, Sym s) {
    switch (s) {
    case Sym::A: {
      return a;
    }
    case Sym::B: {
      return b;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P sym_rec(P a, P b, Sym s) {
    return sym_rect<P>(std::move(a), std::move(b), s);
  }

  using value = crane::obj;

  struct D {
    using nt = Sym;
    using nt_semty = std::optional<value>;
  };

  using R = P<D>;
  static uint64_t get(Sym _x, const R::result &r);
  static uint64_t getA(const R::result &r);
  static inline const uint64_t test = get(
      Sym::A, R::result::unique(
                  std::make_optional<crane::obj>(crane::obj(UINT64_C(7))))) +
                                      get(Sym::B,
                                          R::result::unique(
                                              std::optional<crane::obj>()));
  static inline const uint64_t test2 =
      getA(R::result::unique(
          std::make_optional<crane::obj>(crane::obj(UINT64_C(7))))) +
      getA(R::result::unique(std::optional<crane::obj>()));
  static uint64_t getT(Sym _x, const R::tagged<uint64_t> &r);
  static inline const uint64_t test3 =
      getT(Sym::A, R::tagged<uint64_t>::tag(4, std::make_optional<crane::obj>(
                                                   crane::obj(UINT64_C(7))))) +
      getT(Sym::B, R::tagged<uint64_t>::tag(4, std::optional<crane::obj>()));

  template <typename A> struct res {
    // TYPES
    struct Res0 {
      A a;
    };

    struct NoRes {};

    using variant_t = std::variant<Res0, NoRes>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    res() {}

    explicit res(Res0 _v) : v_(std::move(_v)) {}

    explicit res(NoRes _v) : v_(_v) {}

    template <typename U>
      requires crane_convertible<A, const U &>
    res(const res<U> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename res<U>::Res0>(_other.v())) {
              const auto &[a] = std::get<typename res<U>::Res0>(_other.v());
              return Res0{[&]() -> A {
                if constexpr (crane_convertible<A, const U &>) {
                  return crane_convert<A>(a);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else {
              return NoRes{};
            }
          }()) {}

    static res<A> res0(A a) { return res<A>(Res0{std::move(a)}); }

    static res<A> nores() { return res<A>(NoRes{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const A &>
  static P res_rect(F &&res0, P noRes, const res<A> &r) {
    if (std::holds_alternative<typename res<A>::NoRes>(r.v())) {
      return noRes;
    }
    const auto &[a] = std::get<typename res<A>::Res0>(r.v());
    return res0(a);
  }

  template <typename A, typename P, typename F>
  static P res_rec(F &&res0, P noRes, const res<A> &r) {
    return res_rect<A, P>(res0, std::move(noRes), r);
  }

  struct D2 {
    using nt = Sym;
    using nt_semty = res<value>;
  };

  using R2 = P<D2>;
  static uint64_t getR(Sym _x, const R2::result &r);
  static inline const uint64_t test4 =
      getR(Sym::A, R2::result::unique(res<crane::obj>::res0(UINT64_C(7)))) +
      getR(Sym::B, R2::result::unique(res<crane::obj>::nores()));
};
