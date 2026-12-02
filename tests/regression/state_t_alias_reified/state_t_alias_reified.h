#pragma once
/// @file

#include <crane_itree.h>
#include <cstdint>
#include <memory>
#include <utility>

struct Monads {
  template <typename S, template <typename> class M, typename A>
  using stateT = crane::fn<M<std::pair<S, A>>(S)>;
};

template <typename CraneTcArg>
using crane_carrier_tc_609e8855cd7ad294 = std::shared_ptr<ITree<CraneTcArg>>;

struct StateTAliasReified {
  [[gnu::used]] static inline const Monads::stateT<
      uint64_t, crane_carrier_tc_609e8855cd7ad294, uint64_t> tick =
      [](uint64_t s) { return itree_ret(std::make_pair(s + 1, s)); };
  static Monads::stateT<uint64_t, crane_carrier_tc_609e8855cd7ad294, uint64_t>
  twice(std::type_identity_t<
      Monads::stateT<uint64_t, crane_carrier_tc_609e8855cd7ad294, uint64_t>> c);
  static std::shared_ptr<ITree<std::pair<uint64_t, uint64_t>>> run(uint64_t n);
  template <typename R> using M = std::shared_ptr<ITree<R>>;
  [[gnu::used]] static inline const M<uint64_t> seed = itree_ret(UINT64_C(7));
  static M<uint64_t> plus_one(std::shared_ptr<ITree<uint64_t>> m);
  static inline const M<uint64_t> from_seed =
      itree_bind(seed, [](uint64_t x) { return plus_one(itree_ret(x)); });
  static M<uint64_t> seeded(uint64_t n);
};
