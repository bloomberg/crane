#pragma once
/// @file
/// `Set Crane NonAtomicRc` with `Set Crane SharedVariant` and `Set Crane Format Style "None"`: `shared_variant.h` is emitted ahead of `rc.h` (which clang-format would otherwise sort first) and must include `<atomic>` itself for `std::memory_order_acquire`.

#include <cstdint>
#include <utility>
#define CRANE_NON_ATOMIC_RC 1
#include "crane_variant.h"
#include "shared_variant.h"
#include "rc.h"





struct AtomicInclude {
struct tree {
  // TYPES
struct Leaf {

};
struct Node {
crane::shared_box<tree> l;
crane::shared_box<tree> r;
};
using variant_t = crane::shared_variant<Leaf, Node>;
private:
  // DATA
variant_t v_;
public:
  // CREATORS
tree() {}
explicit tree(Leaf _v) : v_(_v) {}
explicit tree(Node _v) : v_(std::move(_v)) {}
static tree leaf() {
return tree(Leaf{});}
static tree node(tree l, tree r) {
return tree(Node{crane::shared_box<tree>::make(std::move(l)), crane::shared_box<tree>::make(std::move(r))});}
  // MANIPULATORS
inline variant_t& v_mut() {
return v_;}
  // ACCESSORS
const variant_t& v() const {
return v_;}
};template <typename P, typename F1>static P tree_rect(P f, F1&& f0, const tree& t){
if (crane::holds_alternative<tree::Leaf>(t.v())) {
return f;
} else {
const auto& [l, r] = crane::get<tree::Node>(t.v());
return f0(*l, tree_rect<P>(f, f0, *l), *r, tree_rect<P>(f, f0, *r));
}}template <typename P, typename F1>static P tree_rec(P f, F1&& f0, const tree& t){
return tree_rect<P>(std::move(f), f0, t);}static uint64_t size(const tree& t);
static inline const uint64_t sample = size(tree::node(tree::node(tree::leaf(), tree::leaf()), tree::leaf()));
};
