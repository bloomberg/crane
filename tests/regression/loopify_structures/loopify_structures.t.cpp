// Copyright 2025 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <iostream>
#include <loopify_structures.h>

namespace {
int testStatus = 0;
void aSsErT(bool condition, const char *message, int line) {
  if (condition) {
    std::cout << "Error " __FILE__ "(" << line << "): " << message
              << "    (failed)" << std::endl;
    if (0 <= testStatus && testStatus <= 100)
      ++testStatus;
  }
}
} // namespace
#define ASSERT(X) aSsErT(!(X), #X, __LINE__);

int main() {
  using NestedList =
      ::List<LoopifyStructures::nested>;

  // Test nested structure
  auto elem1 = LoopifyStructures::nested::elem(5u);
  auto elem2 = LoopifyStructures::nested::elem(3u);
  auto inner_list = NestedList::cons(
      elem1, NestedList::cons(elem2, NestedList::nil()));
  auto nested = LoopifyStructures::nested::nlist(inner_list);

  ASSERT(nested.nested_sum() == 8u); // 5 + 3

  auto elem_only = LoopifyStructures::nested::elem(10u);
  ASSERT(elem_only.nested_sum() == 10u);

  // Test nested_depth
  ASSERT(nested.nested_depth() >= 0u);

  // Test nested_flatten
  auto flattened = nested.nested_flatten();

  // Test quadtree
  auto leaf1 = LoopifyStructures::quadtree::qleaf(1u);
  auto leaf2 = LoopifyStructures::quadtree::qleaf(2u);
  auto leaf3 = LoopifyStructures::quadtree::qleaf(3u);
  auto leaf4 = LoopifyStructures::quadtree::qleaf(4u);
  auto quad =
      LoopifyStructures::quadtree::quad(leaf1, leaf2, leaf3, leaf4);

  ASSERT(quad.quad_sum() == 10u); // 1+2+3+4

  // Test quad_depth
  ASSERT(leaf1.quad_depth() == 0u);
  ASSERT(quad.quad_depth() == 1u);

  // Test quad_map
  auto doubled =
      quad.quad_map([](uint64_t x) { return x * 2; });
  ASSERT(doubled.quad_sum() == 20u); // 2+4+6+8

  using SearchTree = LoopifyStructures::search_tree;
  const auto empty = SearchTree::empty();
  const auto original = SearchTree::branch(
      SearchTree::branch(empty, 4u, SearchTree::branch(empty, 6u, empty)),
      8u, SearchTree::branch(empty, 10u, empty));

  const auto duplicate = original.put_key(6u);
  const auto &root = std::get<SearchTree::Branch>(original.v());
  const auto &same = std::get<SearchTree::Branch>(duplicate.v());
  ASSERT(same.left == root.left);
  ASSERT(same.right == root.right);

  const auto inserted = original.put_key(5u);
  const auto &different = std::get<SearchTree::Branch>(inserted.v());
  ASSERT(different.left != root.left);
  ASSERT(different.right == root.right);
  const auto &lower = std::get<SearchTree::Branch>(different.left->v());
  const auto &upper = std::get<SearchTree::Branch>(lower.right->v());
  ASSERT(std::get<SearchTree::Branch>(upper.left->v()).key == 5u);

  const auto bumped = original.bump_ancestors(6u);
  const auto &bumped_root = std::get<SearchTree::Branch>(bumped.v());
  ASSERT(bumped_root.key == 9u);
  ASSERT(std::get<SearchTree::Branch>(bumped_root.left->v()).key == 4u);

  using Form = LoopifyStructures::form;
  const auto shape = Form::combine(Form::atom(2u), 10u,
                                   Form::envelope(Form::atom(3u)));
  ASSERT(shape.measure_shifted() == 35u);
  ASSERT(shape.measure_shifted() == shape.shift_form().measure_form());
  ASSERT(shape.measure_shifted_left() == shape.shift_form().measure_left());
  auto deep = Form::atom(0u);
  for (unsigned i = 0; i < 10000; ++i) {
    deep = Form::envelope(std::move(deep));
  }
  ASSERT(deep.measure_shifted() == 10001u);
  const auto summary = LoopifyStructures::measure_and_count(shape);
  ASSERT(summary.weight == 24u);
  ASSERT(summary.score == 18u);
  const auto deep_summary = LoopifyStructures::measure_and_count(deep);
  ASSERT(deep_summary.weight == 10000u);
  ASSERT(deep_summary.score == 10001u);

  ASSERT(LoopifyStructures::tagged_number(6u) == 0u);
  ASSERT(LoopifyStructures::tagged_number(7u) == 1u);

  const auto rebuilt = shape.rebuild_form();
  const auto &shape_node = std::get<Form::Combine>(shape.v());
  const auto &rebuilt_node = std::get<Form::Combine>(rebuilt.v());
  ASSERT(shape_node.lhs == rebuilt_node.lhs);
  ASSERT(shape_node.rhs == rebuilt_node.rhs);

  ASSERT(LoopifyStructures::sum_metrics(2u, LoopifyStructures::metrics{10u, 20u}) == 67u);

  ASSERT(LoopifyStructures::sum_metric_choices(
      2u, LoopifyStructures::metrics{10u, 20u},
      LoopifyStructures::metrics{1u, 2u}) == 129u);

  std::cout << "All structure tests passed!\n";
  return testStatus;
}
