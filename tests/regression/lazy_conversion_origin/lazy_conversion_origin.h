#pragma once
/// @file
/// A coinductive value converted to another instantiation of its type and back.
/// Converting back to the type the source was converted from is the source
/// itself, so a value that goes out and back each round (an erased loop state)
/// does not pile up a layer per round trip. Only a conversion's lazy node
/// remembers its source; a plain suspension's node does not carry those words.
/// The test checks both kinds of node, through the generated stream and through
/// `crane::lazy` directly: run-once, a rethrown exception, the round trip, and
/// the source being released with the conversion.

#include "lazy.h"
#include <cstdint>
#include <utility>
#include <variant>

struct LazyConversionOrigin {
  template <typename A> struct stream {
    // TYPES
    template <typename CraneS0 = stream<A>> struct SCons_ {
      A a0;
      CraneS0 a1;
    };

    using SCons = SCons_<>;
    using variant_t = std::variant<SCons>;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    stream() {}

    explicit stream(SCons _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit stream(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static stream<A> scons(A a0, stream<A> a1) {
      return stream<A>(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<0>, std::move(a0), std::move(a1)));
    }

    explicit stream(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

    template <typename F> static stream<A> lazy_(F &&thunk) {
      return stream<A>(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  static stream<uint64_t> from(uint64_t n);

  template <typename A, typename B>
  static stream<B> smap(const std::type_identity_t<crane::fn<B(A)>> &f,
                        const stream<A> &s) {
    const auto &[x, xs] = std::get<typename stream<A>::SCons>(s.v());
    return stream<B>::lazy_(
        [=, f = f, x = x]() mutable -> typename stream<B>::SCons {
          return {f(x), smap<A, B>(f, xs)};
        });
  }

  template <typename A> static A hd(const stream<A> &s) {
    const auto &[x, _] = std::get<typename stream<A>::SCons>(s.v());
    return x;
  }

  template <typename A> static stream<A> tl(const stream<A> &s) {
    const auto &[_, xs] = std::get<typename stream<A>::SCons>(s.v());
    return xs;
  }

  template <typename A> static A nth(uint64_t n, const stream<A> &s) {
    if (n == 0) {
      return hd<A>(s);
    }
    uint64_t m = n - 1;
    return nth<A>(m, tl<A>(s));
  }

  static uint64_t doubled(uint64_t n);
};
