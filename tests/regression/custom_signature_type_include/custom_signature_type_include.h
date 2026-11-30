#pragma once
/// @file
/// A mapped operation needs to declare only the headers its own text needs
/// beyond those of the mapped types it takes or returns: Crane includes the
/// header of every mapped type the generated code computes with, spelled or
/// not.  `point` is declared by `<complex>`; `origin_at` and `on_axis`
/// build and read one without a `From` of their own, and `is_real` never
/// spells `point` -- the value lives in a temporary -- so only the type the
/// call to `origin_at` returns asks for `<complex>`.

#include <complex>

struct CustomSignatureTypeInclude {
  static bool is_real(bool b);
};
