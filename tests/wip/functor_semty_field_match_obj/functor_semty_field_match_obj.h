#pragma once
/// @file
/// From qedb's verified SQL parser (ParseALot's `parse_result`, Crane
/// fe01f01ed): an inductive in a functor whose field has the parameter's type
/// `nt_semty x`, instantiated with `option (value x)`. A match on the field is
/// emitted on the `crane::obj` without a cast: `v.has_value()` is
/// `std::any::has_value`, true for `None` too, so `test` is 2, not 3. In qedb
/// the same match on a `Res` field does not compile
/// (`no member named 'v' in 'crane::obj'`).

#include "crane_fn.h"
#include <cstdint>
#include <memory>
#include <optional>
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
  static inline const uint64_t test =
      get(Sym::A,
          R::result::unique(std::make_optional<uint64_t>(UINT64_C(7)))) +
      get(Sym::B, R::result::unique(std::optional<crane::obj>()));
};
