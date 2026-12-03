#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct NameClashLetMatch {
  /// Tests for variable name clashes between let-bindings and match bindings.
  struct either {
    // TYPES
    struct Left {
      uint64_t a0;
    };

    struct Right {
      uint64_t a0;
    };

    using variant_t = std::variant<Left, Right>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    either() {}

    explicit either(Left _v) : v_(std::move(_v)) {}

    explicit either(Right _v) : v_(std::move(_v)) {}

    static either left(uint64_t a0) { return either(Left{a0}); }

    static either right(uint64_t a0) { return either(Right{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// Deeply nested let-match-let-match chain.
    uint64_t deep_let_match(const either &e2, const either &e3) const {
      uint64_t a = [&]() {
        if (std::holds_alternative<Left>(this->v())) {
          const auto &[x] = std::get<Left>(this->v());
          return x;
        } else {
          const auto &[x] = std::get<Right>(this->v());
          return x;
        }
      }();
      uint64_t b = [&]() {
        if (std::holds_alternative<Left>(e2.v())) {
          const auto &[y] = std::get<Left>(e2.v());
          uint64_t z = [&]() {
            if (std::holds_alternative<Left>(e3.v())) {
              const auto &[w] = std::get<Left>(e3.v());
              return w;
            } else {
              const auto &[w] = std::get<Right>(e3.v());
              return w;
            }
          }();
          return y + z;
        } else {
          const auto &[y] = std::get<Right>(e2.v());
          return y;
        }
      }();
      return a + b;
    }

    /// Two either values matched in sequence, same field names.
    uint64_t two_eithers(const either &e2) const {
      uint64_t v1 = [&]() {
        if (std::holds_alternative<Left>(this->v())) {
          const auto &[x] = std::get<Left>(this->v());
          return x;
        } else {
          const auto &[x] = std::get<Right>(this->v());
          return x * 2;
        }
      }();
      uint64_t v2 = [&]() {
        if (std::holds_alternative<Left>(e2.v())) {
          const auto &[x] = std::get<Left>(e2.v());
          return x;
        } else {
          const auto &[x] = std::get<Right>(e2.v());
          return x * 3;
        }
      }();
      return v1 + v2;
    }

    /// Match binding used in a nested let that shadows.
    uint64_t match_then_let() const {
      if (std::holds_alternative<Left>(this->v())) {
        const auto &[x] = std::get<Left>(this->v());
        return x + 1;
      } else {
        const auto &[y] = std::get<Right>(this->v());
        return y;
      }
    }

    template <typename P, typename F, typename G>
    P either_rec(F &&left, G &&right) const {
      return this->template either_rect<P>(left, right);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &>
    P either_rect(F &&left, G &&right) const {
      if (std::holds_alternative<Left>(this->v())) {
        const auto &[n] = std::get<Left>(this->v());
        return left(n);
      } else {
        const auto &[n] = std::get<Right>(this->v());
        return right(n);
      }
    }
  };

  struct triple {
    // DATA
    uint64_t a0;
    uint64_t a1;
    uint64_t a2;

    // ACCESSORS
    triple clone() const { return {a0, a1, a2}; }

    // CREATORS
    static triple mktriple(uint64_t a0, uint64_t a1, uint64_t a2) {
      return {a0, a1, a2};
    }

    /// Match on a triple, then match on an either, same-ish names.
    uint64_t triple_then_either(const either &e) const {
      const auto &[a, b, c] = *this;
      uint64_t from_either = [&]() {
        if (std::holds_alternative<either::Left>(e.v())) {
          const auto &[x] = std::get<either::Left>(e.v());
          return x;
        } else {
          const auto &[x] = std::get<either::Right>(e.v());
          return x;
        }
      }();
      return a + b + c + from_either;
    }

    template <typename P, typename F> P triple_rec(F &&mkTriple) const {
      return this->template triple_rect<P>(mkTriple);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &, const uint64_t &,
                                     const uint64_t &>
    P triple_rect(F &&mkTriple) const {
      const auto &[n, n0, n1] = *this;
      return mkTriple(n, n0, n1);
    }
  };

  /// Variable name 'a' used in both let and match binding.
  static uint64_t let_shadows_match(const either &e);
  /// Match where the same variable name is used in multiple branches.
  static uint64_t same_name_branches(const either &e, const triple &t);
};
