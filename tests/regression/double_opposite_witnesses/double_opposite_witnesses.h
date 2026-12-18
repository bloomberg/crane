#pragma once
/// @file

#include "crane_fn.h"
#include <concepts>
#include <cstdint>
#include <stdexcept>
#include <utility>
#include <variant>

/// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
/// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
template <typename A, typename P> struct SigT {
  // DATA
  A x;
  P a1;

  // ACCESSORS
  SigT<A, P> clone() const { return {x, a1}; }

  template <typename U0, typename U1>
    requires crane_convertible<U0, const A &> &&
             crane_convertible<U1, const P &>
  operator SigT<U0, U1>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const A &>) {
                return crane_convert<U0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const P &>) {
                return crane_convert<U1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }

  A projT1() const {
    const auto &[a, _] = *this;
    return a;
  }

  P projT2() const {
    const auto &[_, h] = *this;
    return h;
  }
};

template <typename I>
concept PreCategory = requires {
  typename I::Obj;
  {
    I::identity(std::declval<typename I::Obj>())
  } -> std::convertible_to<crane::obj>;
  {
    I::compose(std::declval<typename I::Obj>(), std::declval<typename I::Obj>(),
               std::declval<typename I::Obj>(), std::declval<crane::obj>(),
               std::declval<crane::obj>())
  } -> std::convertible_to<crane::obj>;
};
template <typename I, typename Obj>
concept PreStableCategory = requires {
  typename I::base_category;
  { I::zero_object() } -> std::convertible_to<typename I::base_category::Obj>;
  {
    I::suspension(std::declval<typename I::base_category::Obj>())
  } -> std::convertible_to<typename I::base_category::Obj>;
};

struct DoubleOppositeWitnessesCase {
  template <typename A> struct Path {
    // ACCESSORS
    Path<A> clone() const { return {}; }

    // CREATORS
    static Path<A> path_refl() { return {}; }
  };

  template <typename A, typename P>
  static P Path_rect(const A &, P path_refl0, const A &, const Path<A> &) {
    return path_refl0;
  }

  template <typename A, typename P>
  static P Path_rec(const A &_x, P path_refl0, const A &_x0,
                    const Path<A> &_x1) {
    return Path_rect<A, P>(_x, std::move(path_refl0), _x0, _x1);
  }

  template <typename A>
  static uint64_t path_code(const A &, const A &, const Path<A> &) {
    return 1;
  }

  using Obj = crane::obj;
  using Hom = crane::obj;

  template <PreCategory PreCategoryI> struct opposite_category {
    using Obj = typename PreCategoryI::Obj;

    static crane::obj identity(typename PreCategoryI::Obj x) {
      return PreCategoryI::identity(std::move(x));
    }

    static crane::obj
    compose(typename PreCategoryI::Obj x, typename PreCategoryI::Obj y,
            typename PreCategoryI::Obj z, crane::obj f, crane::obj g) {
      return PreCategoryI::compose(std::move(z), std::move(y), std::move(x), g,
                                   f);
    }
  };

  template <typename Obj> struct Functor {
    crane::fn<Obj(Obj)> object_of;
    crane::fn<Hom(Obj, Obj, Hom)> morphism_of;
  };

  template <PreCategory PreCategoryI, PreCategory PreCategoryI0,
            PreCategory PreCategoryI1>
  static Functor<typename PreCategoryI::Obj>
  compose_functor(Functor<typename PreCategoryI::Obj> f,
                  Functor<typename PreCategoryI::Obj> g) {
    return Functor<typename PreCategoryI::Obj>{
        [=](const typename PreCategoryI::Obj &x) {
          return f.object_of(g.object_of(x));
        },
        crane_erase_fn<Hom>([=](const typename PreCategoryI::Obj &x,
                                const typename PreCategoryI::Obj &y,
                                const auto &f0) {
          return f.morphism_of(g.object_of(x), g.object_of(y),
                               g.morphism_of(x, y, f0));
        })};
  }

  template <typename PreStableCategoryI>
    requires PreStableCategory<PreStableCategoryI,
                               typename PreStableCategoryI::base_category::Obj>
  struct opposite_prestable_category {
    using base_category =
        opposite_category<typename PreStableCategoryI::base_category>;
    using Obj = typename base_category::Obj;

    static typename PreStableCategoryI::base_category::Obj zero_object() {
      return PreStableCategoryI::zero_object();
    }

    static typename PreStableCategoryI::base_category::Obj
    suspension(typename PreStableCategoryI::base_category::Obj x) {
      return PreStableCategoryI::suspension(std::move(x));
    }
  };

  struct nat_category {
    using Obj = uint64_t;

    static crane::obj identity(uint64_t x) { return x; }

    static crane::obj compose(uint64_t, uint64_t, uint64_t, crane::obj f,
                              crane::obj g) {
      return crane::any_cast<uint64_t>(f) + crane::any_cast<uint64_t>(g);
    }
  };

  static_assert(PreCategory<nat_category>);

  struct toy_prestable {
    using base_category = nat_category;
    using Obj = typename base_category::Obj;

    static Obj zero_object() { return UINT64_C(0); }

    static Obj suspension(uint64_t x) { return x + 1; }
  };

  static_assert(PreStableCategory<toy_prestable, Obj>);

  template <PreCategory PreCategoryI>
  static Functor<typename PreCategoryI::Obj> into_double_opposite_functor() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto erased_fn = crane::immortal(crane_erase_fn<Hom>(
        [](const typename PreCategoryI::Obj &,
           const typename PreCategoryI::Obj &, const auto &f) { return f; }));
    return Functor<typename PreCategoryI::Obj>{
        [](typename PreCategoryI::Obj x) { return x; },
        erased_fn};
  }

  template <PreCategory PreCategoryI>
  static Functor<typename PreCategoryI::Obj> out_of_double_opposite_functor() {
    return into_double_opposite_functor<PreCategoryI>();
  }

  template <typename PreStableCategoryI>
    requires PreStableCategory<PreStableCategoryI,
                               typename PreStableCategoryI::base_category::Obj>
  static SigT<
      Functor<typename PreStableCategoryI::base_category::Obj>,
      SigT<Functor<typename PreStableCategoryI::base_category::Obj>,
           std::pair<
               crane::fn<Path<typename PreStableCategoryI::base_category::Obj>(
                   typename PreStableCategoryI::base_category::Obj)>,
               crane::fn<Path<typename PreStableCategoryI::base_category::Obj>(
                   typename PreStableCategoryI::base_category::Obj)>>>>
  duality_involution() {
    return SigT<
        Functor<typename PreStableCategoryI::base_category::Obj>,
        SigT<
            Functor<typename PreStableCategoryI::base_category::Obj>,
            std::pair<
                crane::fn<Path<typename PreStableCategoryI::base_category::Obj>(
                    typename PreStableCategoryI::base_category::Obj)>,
                crane::fn<Path<typename PreStableCategoryI::base_category::Obj>(
                    typename PreStableCategoryI::base_category::Obj)>>>>::existt(
        into_double_opposite_functor<typename PreStableCategoryI::base_category>(),
        SigT<
            Functor<typename PreStableCategoryI::base_category::Obj>,
            std::pair<
                crane::fn<Path<typename PreStableCategoryI::base_category::Obj>(
                    typename PreStableCategoryI::base_category::Obj)>,
                crane::fn<Path<typename PreStableCategoryI::base_category::Obj>(
                    typename PreStableCategoryI::base_category::Obj)>>>::existt(
            out_of_double_opposite_functor<
                typename PreStableCategoryI::base_category>(),
            std::make_pair(
                crane::fn<Path<typename PreStableCategoryI::base_category::Obj>(
                    typename PreStableCategoryI::base_category::Obj)>(
                    [](typename PreStableCategoryI::base_category::Obj) {
                      return Path<
                          typename PreStableCategoryI::base_category::Obj>::path_refl();
                    }),
                crane::fn<Path<typename PreStableCategoryI::base_category::Obj>(
                    typename PreStableCategoryI::base_category::Obj)>(
                    [](typename PreStableCategoryI::base_category::Obj) {
                      return Path<
                          typename PreStableCategoryI::base_category::Obj>::path_refl();
                    }))));
  }

  static inline const SigT<Functor<toy_prestable::base_category::Obj>,
                           SigT<Functor<toy_prestable::base_category::Obj>,
                                std::pair<crane::fn<Path<uint64_t>(uint64_t)>,
                                          crane::fn<Path<uint64_t>(uint64_t)>>>> toy_duality_involution =
      crane::any_cast<SigT<Functor<toy_prestable::base_category::Obj>,
                           SigT<Functor<toy_prestable::base_category::Obj>,
                                std::pair<crane::fn<Path<uint64_t>(uint64_t)>,
                                          crane::fn<Path<uint64_t>(uint64_t)>>>>>(
          duality_involution<toy_prestable>());
  static inline const Functor<toy_prestable::base_category::Obj> forward_functor =
      toy_duality_involution.projT1();
  static inline const SigT<Functor<toy_prestable::base_category::Obj>,
                           std::pair<crane::fn<Path<uint64_t>(uint64_t)>,
                                     crane::fn<Path<uint64_t>(uint64_t)>>> backward_package =
      toy_duality_involution.projT2();
  static inline const Functor<opposite_prestable_category<
      opposite_prestable_category<toy_prestable>>::base_category::Obj> backward_functor =
      backward_package.projT1();
  static inline const std::pair<crane::fn<Path<uint64_t>(uint64_t)>,
                                crane::fn<Path<uint64_t>(uint64_t)>> identity_witnesses =
      backward_package.projT2();
  static inline const uint64_t forward_object_7 =
      crane::any_cast<uint64_t>(forward_functor.object_of(UINT64_C(7)));
  static inline const uint64_t backward_object_9 =
      crane::any_cast<uint64_t>(backward_functor.object_of(UINT64_C(9)));
  static inline const uint64_t forward_morphism_3 = crane::any_cast<uint64_t>(
      forward_functor.morphism_of(UINT64_C(4), UINT64_C(7), UINT64_C(3)));
  static inline const uint64_t roundtrip_left_11 =
      crane::any_cast<uint64_t>(compose_functor<
          toy_prestable::base_category,
          opposite_prestable_category<
              opposite_prestable_category<toy_prestable>>::base_category,
          toy_prestable::base_category>(backward_functor,
                                        forward_functor)
                                    .object_of(UINT64_C(11)));
  static inline const uint64_t roundtrip_right_13 =
      crane::any_cast<uint64_t>(compose_functor<
          opposite_prestable_category<
              opposite_prestable_category<toy_prestable>>::base_category,
          toy_prestable::base_category,
          opposite_prestable_category<
              opposite_prestable_category<toy_prestable>>::base_category>(
          forward_functor, backward_functor)
                                    .object_of(UINT64_C(13)));
  static inline const uint64_t roundtrip_morphism_5 = crane::any_cast<uint64_t>(
      compose_functor<
          toy_prestable::base_category,
          opposite_prestable_category<
              opposite_prestable_category<toy_prestable>>::base_category,
          toy_prestable::base_category>(backward_functor,
                                        forward_functor)
          .morphism_of(UINT64_C(2), UINT64_C(9), UINT64_C(5)));
  static inline const uint64_t left_identity_code_11 = path_code<uint64_t>(
      crane::any_cast<uint64_t>(compose_functor<
          toy_prestable::base_category,
          opposite_prestable_category<
              opposite_prestable_category<toy_prestable>>::base_category,
          toy_prestable::base_category>(backward_package.projT1(),
                                        toy_duality_involution.projT1())
                                    .object_of(UINT64_C(11))),
      11, identity_witnesses.first(UINT64_C(11)));
  static inline const uint64_t right_identity_code_13 = path_code<uint64_t>(
      crane::any_cast<uint64_t>(compose_functor<
          opposite_prestable_category<
              opposite_prestable_category<toy_prestable>>::base_category,
          toy_prestable::base_category,
          opposite_prestable_category<
              opposite_prestable_category<toy_prestable>>::base_category>(
          toy_duality_involution.projT1(), backward_package.projT1())
                                    .object_of(UINT64_C(13))),
      13, identity_witnesses.second(UINT64_C(13)));
  static inline const uint64_t suspended_zero = crane::any_cast<uint64_t>(
      toy_prestable::suspension(toy_prestable::zero_object()));
};
