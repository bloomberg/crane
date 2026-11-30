#pragma once
/// @file

struct MapsTo {
  /// Every generated header currently declares a global C++ concept named
  /// `MapsTo`. If the extracted Rocq module is also named `MapsTo`, Crane emits
  /// both the concept and a struct with the same global C++ name. The generated
  /// C++ does not compile because the concept name and struct name collide in
  /// the
  /// same namespace.
  static constexpr bool sample = true;
};
