#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct NameClashCtorField {
  /// Fields named like structured binding names: d_a0, d_a1.
  struct clash1 {
    // DATA
    uint64_t d_a0;
    uint64_t d_a1;

    // ACCESSORS
    clash1 clone() const { return {d_a0, d_a1}; }

    // CREATORS
    static clash1 c1(uint64_t d_a0, uint64_t d_a1) { return {d_a0, d_a1}; }

    uint64_t sum_clash1() const {
      const auto &[a, b] = *this;
      return a + b;
    }

    template <typename P, typename F> P clash1_rec(F &&c1) const {
      return this->template clash1_rect<P>(c1);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &, const uint64_t &>
    P clash1_rect(F &&c1) const {
      const auto &[d_a0, d_a1] = *this;
      return c1(d_a0, d_a1);
    }
  };

  /// Field named like the scrutinee variable.
  struct clash2 {
    // TYPES
    struct C2a {
      uint64_t v_0;
    };

    struct C2b {
      uint64_t result;
    };

    using variant_t = std::variant<C2a, C2b>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    clash2() {}

    explicit clash2(C2a _v) : v_(std::move(_v)) {}

    explicit clash2(C2b _v) : v_(std::move(_v)) {}

    static clash2 c2a(uint64_t v_0) { return clash2(C2a{v_0}); }

    static clash2 c2b(uint64_t result) { return clash2(C2b{result}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t get_clash2() const {
      if (std::holds_alternative<C2a>(this->v())) {
        const auto &[v] = std::get<C2a>(this->v());
        return v;
      } else {
        const auto &[r] = std::get<C2b>(this->v());
        return r;
      }
    }

    template <typename P, typename F, typename G>
    P clash2_rec(F &&c2a, G &&c2b) const {
      return this->template clash2_rect<P>(c2a, c2b);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &>
    P clash2_rect(F &&c2a, G &&c2b) const {
      if (std::holds_alternative<C2a>(this->v())) {
        const auto &[v] = std::get<C2a>(this->v());
        return c2a(v);
      } else {
        const auto &[result] = std::get<C2b>(this->v());
        return c2b(result);
      }
    }
  };

  /// Two constructors with fields, match on both in sequence.
  struct pair_ind {
    // DATA
    uint64_t a0;
    uint64_t a1;

    // ACCESSORS
    pair_ind clone() const { return {a0, a1}; }

    // CREATORS
    static pair_ind mkpair(uint64_t a0, uint64_t a1) { return {a0, a1}; }

    pair_ind swap_pair() const {
      const auto &[a, b] = *this;
      return pair_ind::mkpair(b, a);
    }

    template <typename P, typename F> P pair_ind_rec(F &&mkPair) const {
      return this->template pair_ind_rect<P>(mkPair);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &, const uint64_t &>
    P pair_ind_rect(F &&mkPair) const {
      const auto &[n, n0] = *this;
      return mkPair(n, n0);
    }
  };

  /// Nested match where inner and outer have same-named fields.
  struct box {
    // TYPES
    struct Box0 {
      pair_ind a0;
    };

    struct EmptyBox {};

    using variant_t = std::variant<Box0, EmptyBox>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    box() {}

    explicit box(Box0 _v) : v_(std::move(_v)) {}

    explicit box(EmptyBox _v) : v_(_v) {}

    static box box0(pair_ind a0) { return box(Box0{std::move(a0)}); }

    static box emptybox() { return box(EmptyBox{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t unbox_sum() const {
      if (std::holds_alternative<EmptyBox>(this->v())) {
        return 0;
      }
      const auto &[p] = std::get<Box0>(this->v());
      const auto &[a, b0] = p;
      return a + b0;
    }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const pair_ind &>
  static P box_rect(F &&box0, P emptyBox, const box &b) {
    if (std::holds_alternative<box::EmptyBox>(b.v())) {
      return emptyBox;
    }
    const auto &[p] = std::get<box::Box0>(b.v());
    return box0(p);
  }

  template <typename P, typename F>
  static P box_rec(F &&box0, P emptyBox, const box &b) {
    return box_rect<P>(box0, std::move(emptyBox), b);
  }
};
