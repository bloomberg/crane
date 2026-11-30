#pragma once
/// @file
/// Found by Ephyra (round 23, BDE flavour; there inside a `Crane Bake`
/// unit). A module type with a function parameter `op : t -> t -> t`
/// becomes a concept whose requires-clause calls `M::op` on `declval`s.
///
/// Expected: compiles, `result = 8`.
///
/// Fixed: "no template named 'declval' in namespace 'bsl'".  The concept
/// wrote `bsl::declval`, declared in \<bsl_utility.h\>, which nothing
/// included, and the concept's include demands did not name the header
/// `declval` is declared in.  A concept now demands \<utility\> for its
/// `declval`s, which BDE writes `std::declval`, as it writes
/// `std::forward`.

#include <bsl_concepts.h>
#include <bsl_functional.h>
#include <bsl_iostream.h>
#include <bsl_memory.h>
#include <bsl_stdexcept.h>
#include <bsl_string.h>
#include <bsl_type_traits.h>
#include <bsl_variant.h>
#include <bsl_vector.h>
#include <utility>

using namespace BloombergLP;
template <class From, class To>
concept convertible_to = bsl::is_convertible<From, To>::value;

template <class T, class U>
concept same_as = bsl::is_same<T, U>::value && bsl::is_same<U, T>::value;

template <typename M>
concept SIG = requires {
  typename M::t;
  {
    M::op(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> same_as<typename M::t>;
};

struct BdeConceptDeclvalInclude {
  struct N {
    using t = unsigned int;
    static unsigned int op(unsigned int x0_, unsigned int x1_);
  };

  template <SIG E> struct F {
    static typename E::t twice(typename E::t x) { return E::op(x, x); }
  };

  using FN = F<N>;
  static inline const unsigned int result = FN::twice(4u);
};
