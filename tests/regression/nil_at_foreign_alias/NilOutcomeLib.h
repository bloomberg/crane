#pragma once
/// @file
/// The inductive of `NilAtForeignAlias.v`, a constructor of which takes a list
/// at an alias of another library.

#include "crane_fn.h"
#include <stdexcept>
#include <utility>
#include <variant>

#include "Datatypes.h"
#include "NilAliasLib.h"

namespace NilOutcomeLib {
template <typename S> struct Outcome {
  // TYPES
  struct Done {
    typename Datatypes::template List<typename NilAliasLib::label> a0;
    S a1;
  };

  struct Stopped {
    S a0;
  };

  using variant_t = std::variant<Done, Stopped>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Outcome() {}

  explicit Outcome(Done _v) : v_(std::move(_v)) {}

  explicit Outcome(Stopped _v) : v_(std::move(_v)) {}

  template <typename U>
  Outcome(const Outcome<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Outcome<U>::Done>(_other.v())) {
            const auto &[a0, a1] =
                std::get<typename Outcome<U>::Done>(_other.v());
            return Done{a0, [&]() -> S {
              if constexpr (crane_convertible<S, const U &>) {
                return crane_convert<S>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] =
                std::get<typename Outcome<U>::Stopped>(_other.v());
            return Stopped{[&]() -> S {
              if constexpr (crane_convertible<S, const U &>) {
                return crane_convert<S>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Outcome<S>
  done(typename Datatypes::template List<typename NilAliasLib::label> a0,
       S a1) {
    return Outcome<S>(Done{std::move(a0), std::move(a1)});
  }

  static Outcome<S> stopped(S a0) { return Outcome<S>(Stopped{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};
} // namespace NilOutcomeLib
