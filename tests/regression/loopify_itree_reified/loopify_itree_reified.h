#pragma once
/// @file

#include "small_vector.h"
#include <crane_itree.h>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct LoopifyItreeReified {
  /// Consumer fixpoint: traverses an ITree with fuel. This is a regular
  /// fixpoint with recursion on fuel that processes reified ITrees. Should be
  /// loopified normally (nontail with _Enter/_Call frames).
  static uint64_t count_taus(uint64_t fuel,
                             const std::shared_ptr<ITree<uint64_t>> &t);

  /// HOF-pattern cofixpoint body: identity traversal on ITrees. Takes the
  /// recursive function as a parameter @p rec instead of calling itself
  /// directly, following the standard reified ITree cofixpoint pattern. The
  /// guardedness checker unfolds this transparent definition to verify that
  /// recursive calls are under Tau/Vis constructors.
  template <typename R>
  static std::shared_ptr<ITree<R>> pass_body(
      const std::type_identity_t<
          crane::fn<std::shared_ptr<ITree<R>>(std::shared_ptr<ITree<R>>)>> &rec,
      const itreeF_t<R> &ot) {
    if (std::holds_alternative<typename ITree<R>::Ret>(ot)) {
      R r = std::get_if<typename ITree<R>::Ret>(&ot)->value;
      return ITree<R>::ret(std::move(r));
    } else if (std::holds_alternative<typename ITree<R>::Tau>(ot)) {
      auto t_ = std::get_if<typename ITree<R>::Tau>(&ot)->next;
      return itree_tau(rec(std::move(t_)));
    } else {
      auto e = crane_event_as<crane::obj>(
          std::get_if<typename ITree<R>::Vis>(&ot)->effect);
      auto k = std::get_if<typename ITree<R>::Vis>(&ot)->cont;
      return itree_vis(
          std::move(e),
          [=, rec = rec, k = std::move(k)](const auto &x) {
            return rec(k(x));
          });
    }
  }

  /// HOF-pattern cofixpoint: identity traversal that passes through all ITree
  /// nodes unchanged. In reified mode, the cofixpoint passes itself as a
  /// function value to `LoopifyItreeReified::pass_body`, not as a direct
  /// recursive call. Loopify classifies this as No_recursion (correct —
  /// ITree::run() handles iteration). Since itree is custom-extracted,
  /// `cofix_wrap` does not fire. The polymorphic type parameter `{R}` is needed
  /// so the translator generates a template function, ensuring the
  /// self-reference is a template instantiation expression.
  template <typename R>
  static std::shared_ptr<ITree<R>> pass(const std::shared_ptr<ITree<R>> &t) {
    return pass_body<R>(pass<R>, t->observe());
  }

  static inline const uint64_t test_count =
      count_taus(100, ITree<uint64_t>::ret(UINT64_C(42)));
};
