#pragma once
/// @file
/// <tt>Inner\.z</tt> is a constant, written as a static data member, and
/// <tt>P\.z</tt>,
/// defined in a functor, is written as an accessor.  Inside `F`, `I` is an
/// alias of `Inner`, so <tt>I\.z</tt> is <tt>Inner\.z</tt>, read as a data
/// member; that
/// another module has an accessor of the same name says nothing about it.

#include <concepts>
#include <cstdint>

template <typename M>
concept T = requires {
  typename M::t;
  requires (requires {
    {
      M::z
    }
    -> std::convertible_to<typename M::t>;
  } || requires {
    {
      M::z()
    }
    -> std::convertible_to<typename M::t>;
  });
};

struct ModuleAliasValueBesideAccessor {
  struct Outer {
    struct Inner {
      using t = uint64_t;
      static constexpr uint64_t z = 1;
    };

    template <T X> struct P {
      using t = typename X::t;

      static const typename X::t &z() {
        static const typename X::t v = [] {
          if constexpr (requires { X::z(); }) return X::z();
          else return X::z;
        }();
        return v;
      }
    };
  };

  template <T X> struct F {
    using I = typename Outer::Inner;

    static const uint64_t &get() {
      static const uint64_t v = I::z;
      return v;
    }
  };

  using FN = F<Outer::Inner>;
  using PN = Outer::P<Outer::Inner>;
  static inline const uint64_t from_alias = FN::get();
  static inline const uint64_t from_accessor = PN::z();
};
