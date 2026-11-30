#pragma once
/// @file
/// Test: Reified ITree extraction.
///
/// Exercises:
/// - Functions that take `itree` as a parameter (value position),
/// extracted as `std::shared_ptr<ITree<R>>`.
/// - CoFixpoint tree traversal with `observe` / pattern matching on
/// `itreeF` constructors (RetF, TauF, VisF).
/// - A `main` function with automatic wrapper generation.

#include "fn.h"
#include "obj.h"
#include <any>
#include <crane_itree.h>
#include <iostream>
#include <memory>
#include <string>
#include <utility>
#include <variant>

struct ITreeReified {
  /// Pass-through: takes a reified itree and returns it unchanged.
  static std::shared_ptr<ITree<std::monostate>>
  run_tree(std::shared_ptr<ITree<std::monostate>> t);
  /// Sequence two reified itrees.
  static std::shared_ptr<ITree<std::monostate>>
  sequence_trees(std::shared_ptr<ITree<std::monostate>> t1,
                 const std::shared_ptr<ITree<std::monostate>> &t2);
  /// Direct mode (no itree params) should be unchanged.
  static std::shared_ptr<ITree<std::monostate>> test_direct();

  /// Traverse an `itree E T`, logging at every Tau and Vis node.
  /// The result lives in `itree (ioE +' E) T`: original effects on
  /// the right, logging effects (IO) on the left.
  template <typename T2>
  static std::shared_ptr<ITree<T2>>
  with_logging_body(const std::type_identity_t<
      crane::fn<std::shared_ptr<ITree<T2>>(std::shared_ptr<ITree<T2>>)>> &rec,
                    const itreeF_t<T2> &ot) {
    if (std::holds_alternative<typename ITree<T2>::Ret>(ot)) {
      T2 r = std::get_if<typename ITree<T2>::Ret>(&ot)->value;
      return ITree<T2>::ret(std::move(r));
    } else if (std::holds_alternative<typename ITree<T2>::Tau>(ot)) {
      auto t_ = std::get_if<typename ITree<T2>::Tau>(&ot)->next;
      return itree_vis(
          sum1_inl([&]() -> std::any {
            std::cout << std::string("[tau]") << '\n';
            return std::any{};
          }),
          [=, rec = rec, t_ = std::move(t_)](const auto &) {
            return itree_tau(rec(t_));
          });
    } else {
      auto e = crane_event_as<crane::obj>(
          std::get_if<typename ITree<T2>::Vis>(&ot)->effect);
      auto k = std::get_if<typename ITree<T2>::Vis>(&ot)->cont;
      return itree_vis(
          sum1_inl([&]() -> std::any {
            std::cout << std::string("[vis]") << '\n';
            return std::any{};
          }),
          [=, rec = rec, e = std::move(e), k = std::move(k)](const auto &) {
            return itree_vis(sum1_inr(e), [=, rec = rec](const auto &x) {
              return rec(k(x));
            });
          });
    }
  }

  template <typename T2>
  static std::shared_ptr<ITree<T2>>
  with_logging(const std::shared_ptr<ITree<T2>> &t) {
    return with_logging_body<T2>(with_logging<T2>, t->observe());
  }

  /// A simple tree to instrument.
  static std::shared_ptr<ITree<std::monostate>> greet();
  /// Apply with_logging to greet, producing itree (ioE +' ioE) unit.
  static std::shared_ptr<ITree<std::monostate>> test_logging();
  /// ---- Main (auto-wrapper) ----
  static std::shared_ptr<ITree<std::monostate>> main();
};
