// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// The saturation arithmetic of <numeric>, under the names of C++26:
// [crane::saturating_add] and the rest.  The C++26 working draft called them
// [std::add_sat], [std::sub_sat], [std::mul_sat] and [std::saturate_cast];
// the final text renamed them [std::saturating_add] and so on
// (__cpp_lib_saturation_arithmetic 202603L).  A library declares one set or
// the other (libc++ 22 the draft's, libc++ 23 only the final ones), so the
// generated code names these and compiles with either.
#pragma once
#include <numeric>

namespace crane {

#if defined(__cpp_lib_saturation_arithmetic) && __cpp_lib_saturation_arithmetic >= 202603L
using std::saturating_add;
using std::saturating_cast;
using std::saturating_mul;
using std::saturating_sub;
#else
template <class T> constexpr T saturating_add(T x, T y) noexcept { return std::add_sat(x, y); }
template <class T> constexpr T saturating_sub(T x, T y) noexcept { return std::sub_sat(x, y); }
template <class T> constexpr T saturating_mul(T x, T y) noexcept { return std::mul_sat(x, y); }
template <class R, class T> constexpr R saturating_cast(T x) noexcept { return std::saturate_cast<R>(x); }
#endif

} // namespace crane
