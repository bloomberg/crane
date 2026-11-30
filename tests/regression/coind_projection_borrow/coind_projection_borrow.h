#pragma once
/// @file
/// A coinductive's field projections are split by `Borrow_projection`: an
/// lvalue receiver gets a reference into the receiver, a temporary one gets
/// a copy, so no projection of a call's result dangles.  The projections are
/// methods because `Stream` is eponymous with `stream`.
///
/// Streams are only consumed here; the test driver builds them.  Producing
/// one in this layout meets one of two unrelated bugs, recorded as
/// `tests/wip/cofix_nested_eponymous_undefined` and
/// `tests/wip/cofix_ctor_outside_eponymous`.

#include "fn.h"
#include "lazy.h"
#include <cstdint>
#include <utility>
#include <variant>

struct CoindProjectionBorrow {
  struct Stream {
    struct stream {
      // TYPES
      template <typename CraneS0 = stream> struct Scons_ {
        uint64_t a0;
        CraneS0 a1;
      };

      using Scons = Scons_<>;
      using variant_t = std::variant<Scons>;

    private:
      // DATA
      crane::lazy<variant_t> lazy_v_;

    public:
      // CREATORS
      stream() {}

      explicit stream(Scons _v)
          : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

      explicit stream(crane::fn<variant_t()> _thunk)
          : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

      static stream scons(uint64_t a0, stream a1) {
        return stream(crane::lazy<variant_t>(
            std::in_place, std::in_place_index<0>, a0, std::move(a1)));
      }

      explicit stream(crane::lazy<variant_t> _cell)
          : lazy_v_(std::move(_cell)) {}

      template <typename F> static stream lazy_(F &&thunk) {
        return stream(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
      }

      // ACCESSORS
      const variant_t &v() const { return lazy_v_.force(); }

      const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }

      const uint64_t &hd() const & {
        const auto &[a0, _] = std::get<typename stream::Scons>(this->v());
        return a0;
      }

      uint64_t hd() const && {
        const auto &[a0, _] = std::get<typename stream::Scons>(this->v());
        return a0;
      }

      const stream &tl() const & {
        const auto &[_, a1] = std::get<typename stream::Scons>(this->v());
        return a1;
      }

      stream tl() const && {
        const auto &[_, a1] = std::get<typename stream::Scons>(this->v());
        return a1;
      }
    };
  };

  /// A stream returned by value: a call to it is a temporary receiver.
  static Stream::stream skip2(const Stream::stream &s);
  /// Projections whose receivers are temporaries.
  static uint64_t third(const Stream::stream &s);
  /// Projections whose receiver is a parameter, an lvalue.
  static uint64_t sum_two(const Stream::stream &s);
};
