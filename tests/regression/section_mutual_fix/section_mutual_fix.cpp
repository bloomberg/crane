#include "section_mutual_fix.h"

List<uint64_t> SectionMutualFix::tree_sum(const SectionMutualFix::env &e,
                                          bool b, List<uint64_t> acc,
                                          const SectionMutualFix::tree &t) {
  if (std::holds_alternative<SectionMutualFix::tree::Leaf>(t.v())) {
    return e.names.app(std::move(acc));
  }
  const auto &[fs, f] = std::get<SectionMutualFix::tree::Node>(t.v());
  return fs->template map<List<uint64_t>>(
      [=, e = e](const SectionMutualFix::tree &t_) {
        return tree_sum(e, b, e.more.app(acc), t_);
      })
      .template concat<uint64_t>().app(forest_sum(e, acc, *f));
}

List<uint64_t> SectionMutualFix::forest_sum(const SectionMutualFix::env &e,
                                            List<uint64_t> acc,
                                            const SectionMutualFix::forest &f) {
  if (std::holds_alternative<SectionMutualFix::forest::FNil>(f.v())) {
    return e.names;
  }
  const auto &[t, tl] = std::get<SectionMutualFix::forest::FCons>(f.v());
  const auto &e_more = e.more;
  return tree_sum(e, true, acc, *t).template map<List<uint64_t>>(
      [=](uint64_t x) {
        return List<uint64_t>::cons(x, e_more);
      })
      .template concat<uint64_t>().app(forest_sum(e, acc, *tl));
}

List<uint64_t> SectionMutualFix::go(const SectionMutualFix::env &e,
                                    const SectionMutualFix::tree &t) {
  return tree_sum(e, false, List<uint64_t>::nil(), t);
}
