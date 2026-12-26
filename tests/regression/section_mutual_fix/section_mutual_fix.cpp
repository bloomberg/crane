#include "section_mutual_fix.h"

List<uint64_t> SectionMutualFix::tree_sum(const SectionMutualFix::env &e,
                                          bool x, const List<uint64_t> &x0,
                                          const SectionMutualFix::tree &x1) {
  auto tree_sum0_impl =
      [=, e = e](auto &_self_tree_sum0, auto &_self_forest_sum0, bool b,
                 List<uint64_t> acc,
                 SectionMutualFix::tree t) -> List<uint64_t> {
        if (std::holds_alternative<SectionMutualFix::tree::Leaf>(t.v())) {
          return e.names.app(std::move(acc));
        } else {
          const auto &[fs, f] = std::get<SectionMutualFix::tree::Node>(t.v());
          const auto &e_more = e.more;
          return fs->template map<List<uint64_t>>(
              [=](const SectionMutualFix::tree &t_) {
                return _self_tree_sum0(_self_tree_sum0, _self_forest_sum0, b,
                                       e_more.app(acc), t_);
              })
              .template concat<uint64_t>().app(_self_forest_sum0(
                  _self_tree_sum0, _self_forest_sum0, acc, *f));
        }
      };
  auto forest_sum0_impl = [=, e = e](
      auto &_self_tree_sum0, auto &_self_forest_sum0, List<uint64_t> acc,
      SectionMutualFix::forest f) -> List<uint64_t> {
    if (std::holds_alternative<SectionMutualFix::forest::FNil>(f.v())) {
      return e.names;
    } else {
      const auto &[t, tl] = std::get<SectionMutualFix::forest::FCons>(f.v());
      const auto &e_more1 = e.more;
      return _self_tree_sum0(_self_tree_sum0, _self_forest_sum0, true, acc,
                             *t)
          .template map<List<uint64_t>>(
              [=](uint64_t x2) {
                return List<uint64_t>::cons(x2, e_more1);
              })
          .template concat<uint64_t>().app(
              _self_forest_sum0(_self_tree_sum0, _self_forest_sum0, acc, *tl));
    }
  };
  auto tree_sum0 = [=](bool b, List<uint64_t> acc,
                       SectionMutualFix::tree t) -> List<uint64_t> {
    return tree_sum0_impl(tree_sum0_impl, forest_sum0_impl, b, std::move(acc),
                          std::move(t));
  };
  auto forest_sum0 = [=, forest_sum0_impl = std::move(forest_sum0_impl),
                      tree_sum0_impl = std::move(tree_sum0_impl)](
      List<uint64_t> acc,
      SectionMutualFix::forest f) -> List<uint64_t> {
    return forest_sum0_impl(tree_sum0_impl, forest_sum0_impl, std::move(acc),
                            std::move(f));
  };
  return tree_sum0(x, x0, x1);
}

List<uint64_t>
SectionMutualFix::forest_sum(const SectionMutualFix::env &e,
                             const List<uint64_t> &x,
                             const SectionMutualFix::forest &x0) {
  auto tree_sum0_impl =
      [=, e = e](auto &_self_tree_sum0, auto &_self_forest_sum0, bool b,
                 List<uint64_t> acc,
                 SectionMutualFix::tree t) -> List<uint64_t> {
        if (std::holds_alternative<SectionMutualFix::tree::Leaf>(t.v())) {
          return e.names.app(std::move(acc));
        } else {
          const auto &[fs, f] = std::get<SectionMutualFix::tree::Node>(t.v());
          const auto &e_more = e.more;
          return fs->template map<List<uint64_t>>(
              [=](const SectionMutualFix::tree &t_) {
                return _self_tree_sum0(_self_tree_sum0, _self_forest_sum0, b,
                                       e_more.app(acc), t_);
              })
              .template concat<uint64_t>().app(_self_forest_sum0(
                  _self_tree_sum0, _self_forest_sum0, acc, *f));
        }
      };
  auto forest_sum0_impl = [=, e = e](
      auto &_self_tree_sum0, auto &_self_forest_sum0, List<uint64_t> acc,
      SectionMutualFix::forest f) -> List<uint64_t> {
    if (std::holds_alternative<SectionMutualFix::forest::FNil>(f.v())) {
      return e.names;
    } else {
      const auto &[t, tl] = std::get<SectionMutualFix::forest::FCons>(f.v());
      const auto &e_more1 = e.more;
      return _self_tree_sum0(_self_tree_sum0, _self_forest_sum0, true, acc,
                             *t)
          .template map<List<uint64_t>>(
              [=](uint64_t x1) {
                return List<uint64_t>::cons(x1, e_more1);
              })
          .template concat<uint64_t>().app(
              _self_forest_sum0(_self_tree_sum0, _self_forest_sum0, acc, *tl));
    }
  };
  auto tree_sum0 = [=](bool b, List<uint64_t> acc,
                       SectionMutualFix::tree t) -> List<uint64_t> {
    return tree_sum0_impl(tree_sum0_impl, forest_sum0_impl, b, std::move(acc),
                          std::move(t));
  };
  List<uint64_t> acc0 = x;
  SectionMutualFix::forest f0 = x0;
  return forest_sum0_impl(tree_sum0_impl, forest_sum0_impl, std::move(acc0),
                          std::move(f0));
}

List<uint64_t> SectionMutualFix::go(const SectionMutualFix::env &e,
                                    const SectionMutualFix::tree &t) {
  return tree_sum(e, false, List<uint64_t>::nil(), t);
}
