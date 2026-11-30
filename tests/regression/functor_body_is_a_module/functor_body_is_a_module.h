#pragma once
/// @file
/// A functor whose body is a module rather than a structure: `Id` is its
/// own parameter and `Const` is `Nat_T` whatever it is applied to.  Each
/// becomes a struct template deriving from that module, as a functor
/// whose body applies another functor does, so its applications have the
/// module's members.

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

struct FunctorBodyIsAModule {
  struct Nat_T {
    using t = uint64_t;
    static constexpr uint64_t z = 3;
  };

  struct Seven {
    using t = uint64_t;
    static constexpr uint64_t z = 7;
  };

  template <T X> struct Id : X {};

  template <T X> struct Const : Nat_T {};

  using I = Id<Seven>;
  using C = Const<Seven>;
  static inline const uint64_t from_id = I::z;
  static inline const uint64_t from_const = C::z;
};
