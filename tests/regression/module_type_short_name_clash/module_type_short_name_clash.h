#pragma once
/// @file
/// Crane bug: two module types with the same short name, declared in
/// different modules, become two C++ concepts with the same name.  A
/// concept cannot be declared inside a struct, so each is emitted at
/// namespace scope under its short name, `T`: "redefinition of concept 'T'
/// with different template parameters or requirements".  The standard
/// library hits it when `FMapList` and `MSetList` are used together: the
/// two libraries' `OrderedType` module types clash.

#include <concepts>
#include <cstdint>

template <typename M>
concept A_T = requires {
  requires (requires {
    {
      M::x
    }
    -> std::convertible_to<uint64_t>;
  } || requires {
    {
      M::x()
    }
    -> std::convertible_to<uint64_t>;
  });
};
template <typename M>
concept B_T = requires {
  requires (requires {
    {
      M::y
    }
    -> std::convertible_to<bool>;
  } || requires {
    {
      M::y()
    }
    -> std::convertible_to<bool>;
  });
};

struct ModuleTypeShortNameClash {
  struct A {
    template <A_T X> struct F {
      static const uint64_t &get() {
        static const uint64_t v = X::x + UINT64_C(1);
        return v;
      }
    };
  };

  struct B {
    template <B_T X> struct F {
      static const uint64_t &get() {
        static const uint64_t v = (X::y ? UINT64_C(1) : UINT64_C(0));
        return v;
      }
    };
  };

  struct IA {
    static constexpr uint64_t x = 4;
  };

  struct IB {
    static constexpr bool y = true;
  };

  using FA = A::F<IA>;
  using FB = B::F<IB>;
  static inline const uint64_t result = FA::get() + FB::get();
};
