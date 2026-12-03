#pragma once
/// @file

#include <utility>

/// An enum eponymous with the module that is extracted is not promoted into the
/// module's struct: it stays an `enum class` member, and the module's other
/// definitions stay members beside it. Promoting it wrote
/// `struct EponymousEnumModule { enum class EponymousEnumModule {...}; }`, a
/// member named like its class, and dropped every other definition.
struct EponymousEnumModule {
  enum class eponymousEnumModule { RED, GREEN, BLUE };

  template <typename P>
  static P eponymousEnumModule_rect(P red, P green, P blue,
                                    eponymousEnumModule e) {
    switch (e) {
    case eponymousEnumModule::RED: {
      return red;
    }
    case eponymousEnumModule::GREEN: {
      return green;
    }
    case eponymousEnumModule::BLUE: {
      return blue;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P eponymousEnumModule_rec(P red, P green, P blue,
                                   eponymousEnumModule e) {
    return eponymousEnumModule_rect<P>(std::move(red), std::move(green),
                                       std::move(blue), e);
  }

  static eponymousEnumModule next(eponymousEnumModule c);
  static bool is_red(eponymousEnumModule c);
};
