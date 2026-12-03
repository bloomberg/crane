#pragma once
/// @file

#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

/// A constructor field whose type is a custom applied to a functor's parameter
/// type: `lhs : option nt`, `option` a custom, its inductive declared in the
/// parameter's signature. Extraction carried the type argument `nt` among the
/// custom's term arguments too, and the field's conversion read it as a value
/// -- a callee no callable plan exists for. From ParseALot's
/// `SllOptimizationSound`.
template <typename M>
concept T = requires {
  typename M::nt;
  typename M::frame;
};

struct FunctorParamCtorField {
  template <T D> struct Impl {
    static typename D::frame mk(typename D::nt x) {
      return D::frame::fr(std::make_optional<typename D::nt>(std::move(x)), 0);
    }

    static uint64_t depth(const typename D::frame &f) {
      const auto &[_, n] = f;
      return n;
    }
  };

  struct Names {
    using nt = bool;

    struct frame {
      // DATA
      std::optional<nt> lhs;
      uint64_t n;

      // ACCESSORS
      frame clone() const { return {lhs, n}; }

      // CREATORS
      static frame fr(std::optional<nt> lhs, uint64_t n) {
        return {std::move(lhs), n};
      }
    };

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const std::optional<bool> &,
                                     const uint64_t &>
    static P frame_rect(F &&fr, const frame &f) {
      const auto &[lhs, n] = f;
      return fr(lhs, n);
    }

    template <typename P, typename F>
    static P frame_rec(F &&fr, const frame &f) {
      return frame_rect<P>(fr, f);
    }
  };

  using NamesImpl = Impl<Names>;
  static uint64_t made_depth(bool b);
};
