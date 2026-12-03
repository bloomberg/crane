#pragma once
/// @file
/// A `let` whose type erasure removes entirely -- a semantic value typed by a
/// type its functor parameter computes from a value -- binds a box, which is
/// not to be cast to the enclosing function's result. ParseALot's `multistep`
/// threw `bad_any_cast` here.

#include "crane_fn.h"
#include <concepts>
#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

template <typename M>
concept SYMS = requires {
  typename M::semty;
  {
    M::cast(std::declval<uint64_t>(), std::declval<uint64_t>(),
            std::declval<crane::obj>())
  } -> std::same_as<crane::obj>;
  { M::default_(std::declval<uint64_t>()) } -> std::same_as<crane::obj>;
  {
    M::size(std::declval<uint64_t>(), std::declval<crane::obj>())
  } -> std::same_as<uint64_t>;
};

struct ErasedLetNotResultType {
  template <SYMS S> struct Parser {
    struct result {
      // TYPES
      struct Unique {
        crane::obj a0;
      };

      struct Ambig {
        crane::obj a0;
      };

      struct Reject {
        uint64_t a0;
      };

      using variant_t = std::variant<Unique, Ambig, Reject>;

    private:
      // DATA
      variant_t v_;

    public:
      // CREATORS
      result() {}

      explicit result(Unique _v) : v_(std::move(_v)) {}

      explicit result(Ambig _v) : v_(std::move(_v)) {}

      explicit result(Reject _v) : v_(std::move(_v)) {}

      static result unique(crane::obj a0) {
        return result(Unique{std::move(a0)});
      }

      static result ambig(crane::obj a0) {
        return result(Ambig{std::move(a0)});
      }

      static result reject(uint64_t a0) { return result(Reject{a0}); }

      // MANIPULATORS
      inline variant_t &v_mut() { return v_; }

      // ACCESSORS
      const variant_t &v() const { return v_; }
    };

    template <typename T1, typename F, typename G, typename H>
      requires std::is_invocable_r_v<T1, H &, const uint64_t &>
    static T1 result_rect(uint64_t, F &&unique, G &&ambig, H &&reject,
                          const result &r) {
      if (std::holds_alternative<typename result::Unique>(r.v())) {
        const auto &[s] = std::get<typename result::Unique>(r.v());
        return crane_call_erased(unique, s);
      } else if (std::holds_alternative<typename result::Ambig>(r.v())) {
        const auto &[s] = std::get<typename result::Ambig>(r.v());
        return crane_call_erased(ambig, s);
      } else {
        const auto &[n] = std::get<typename result::Reject>(r.v());
        return reject(n);
      }
    }

    template <typename T1, typename F, typename G, typename H>
    static T1 result_rec(uint64_t _x, F &&unique, G &&ambig, H &&reject,
                         const result &r) {
      return result_rect<T1>(_x, unique, ambig, reject, r);
    }

    static result finish(uint64_t x, uint64_t x_, bool un, crane::obj v_) {
      if (x_ == x) {
        auto v = S::cast(x_, x, std::move(v_));
        return un ? result::unique(std::move(v)) : result::ambig(std::move(v));
      }
      return result::reject(1);
    }

    static uint64_t measure(uint64_t x, const result &r) {
      if (std::holds_alternative<typename result::Unique>(r.v())) {
        const auto &[v] = std::get<typename result::Unique>(r.v());
        return S::size(x, v);
      } else if (std::holds_alternative<typename result::Ambig>(r.v())) {
        const auto &[v] = std::get<typename result::Ambig>(r.v());
        return 100 + S::size(x, v);
      } else {
        const auto &[n] = std::get<typename result::Reject>(r.v());
        return 1000 + n;
      }
    }
  };

  struct Syms {
    using semty = crane::obj;
    static semty cast(uint64_t _x, uint64_t _x0, semty v);
    static semty default_(uint64_t n);
    static uint64_t size(uint64_t n, semty b);
  };

  using P = Parser<Syms>;
  static inline const uint64_t run =
      P::measure(UINT64_C(3),
                 P::finish(UINT64_C(3), UINT64_C(3), true, UINT64_C(7))) +
      P::measure(UINT64_C(3),
                 P::finish(UINT64_C(3), UINT64_C(3), false, UINT64_C(7))) +
      P::measure(UINT64_C(3),
                 P::finish(UINT64_C(3), UINT64_C(4), true, UINT64_C(7)));
};
