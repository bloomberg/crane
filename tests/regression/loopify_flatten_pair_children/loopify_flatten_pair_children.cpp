#include "loopify_flatten_pair_children.h"

List<uint64_t> LoopifyFlattenPairChildren::Pairs::flatten(
    const LoopifyFlattenPairChildren::Pairs::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    LoopifyFlattenPairChildren::Pairs::tree t;
  };

  struct _call_map {
    List<std::pair<LoopifyFlattenPairChildren::Pairs::tree, uint64_t>> l;
  };

  struct _after_first_map {
    std::shared_ptr<LoopifyFlattenPairChildren::Pairs::tree> last;
  };

  struct _after_second_flatten {
    List<List<uint64_t>> map_cs;
  };

  struct _after_first_flatten {
    std::shared_ptr<
        List<std::pair<LoopifyFlattenPairChildren::Pairs::tree, uint64_t>>> l0;
  };

  struct _after_second_map {
    List<uint64_t> flatten_result;
  };

  using _frame =
      std::variant<_call, _call_map, _after_first_map, _after_second_flatten,
                   _after_first_flatten, _after_second_map>;
  List<uint64_t> _result{};
  List<List<uint64_t>> _result_map{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<LoopifyFlattenPairChildren::Pairs::tree::Leaf>(
              t.v_mut())) {
        auto &[es] =
            std::get<LoopifyFlattenPairChildren::Pairs::tree::Leaf>(t.v_mut());
        _result = std::move(es);
      } else {
        auto &[cs, last] =
            std::get<LoopifyFlattenPairChildren::Pairs::tree::Node>(t.v_mut());
        _stack.emplace_back(_after_first_map{last});
        _stack.emplace_back(_call_map{*cs});
      }
    } else if (std::holds_alternative<_call_map>(_popped)) {
      auto [l] = std::move(std::get<_call_map>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<
              List<std::pair<LoopifyFlattenPairChildren::Pairs::tree,
                             uint64_t>>::Nil>(l.v())) {
        _result_map = List<List<uint64_t>>::nil();
      } else {
        const auto &[a, l0] = std::get<List<
            std::pair<LoopifyFlattenPairChildren::Pairs::tree,
                      uint64_t>>::Cons>(l.v());
        _stack.emplace_back(_after_first_flatten{l0});
        _stack.emplace_back(_call{a.first});
      }
    } else if (std::holds_alternative<_after_first_map>(_popped)) {
      auto [last] = std::move(std::get<_after_first_map>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_flatten{std::move(_result_map)});
      _stack.emplace_back(_call{*last});
    } else if (std::holds_alternative<_after_second_flatten>(_popped)) {
      auto [map_cs] = std::move(std::get<_after_second_flatten>(_popped));
      _stack.pop_back();
      _result = map_cs.template concat<uint64_t>().app(std::move(_result));
    } else if (std::holds_alternative<_after_first_flatten>(_popped)) {
      auto [l0] = std::move(std::get<_after_first_flatten>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_map{std::move(_result)});
      _stack.emplace_back(_call_map{*l0});
    } else {
      auto [flatten_result] = std::move(std::get<_after_second_map>(_popped));
      _stack.pop_back();
      _result_map = List<List<uint64_t>>::cons(std::move(flatten_result),
                                               std::move(_result_map));
    }
  }
  return _result;
}

List<uint64_t> LoopifyFlattenPairChildren::Plain::pflatten(
    const LoopifyFlattenPairChildren::Plain::ptree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyFlattenPairChildren::Plain::ptree *t;
  };

  struct _call_map {
    const List<LoopifyFlattenPairChildren::Plain::ptree> *l;
  };

  struct _after_first_map {
    const LoopifyFlattenPairChildren::Plain::ptree *last;
  };

  struct _after_second_pflatten {
    List<List<uint64_t>> map_cs;
  };

  struct _after_first_pflatten {
    const List<LoopifyFlattenPairChildren::Plain::ptree> *l0;
  };

  struct _after_second_map {
    List<uint64_t> pflatten_a;
  };

  using _frame =
      std::variant<_call, _call_map, _after_first_map, _after_second_pflatten,
                   _after_first_pflatten, _after_second_map>;
  List<uint64_t> _result{};
  List<List<uint64_t>> _result_map{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyFlattenPairChildren::Plain::ptree &t =
          *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<
              LoopifyFlattenPairChildren::Plain::ptree::PLeaf>(t.v())) {
        const auto &[es] =
            std::get<LoopifyFlattenPairChildren::Plain::ptree::PLeaf>(t.v());
        _result = es;
      } else {
        const auto &[cs, last] =
            std::get<LoopifyFlattenPairChildren::Plain::ptree::PNode>(t.v());
        _stack.emplace_back(_after_first_map{last.get()});
        _stack.emplace_back(_call_map{cs.get()});
      }
    } else if (std::holds_alternative<_call_map>(_popped)) {
      const List<LoopifyFlattenPairChildren::Plain::ptree> &l =
          *std::get<_call_map>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<
              List<LoopifyFlattenPairChildren::Plain::ptree>::Nil>(l.v())) {
        _result_map = List<List<uint64_t>>::nil();
      } else {
        const auto &[a, l0] =
            std::get<List<LoopifyFlattenPairChildren::Plain::ptree>::Cons>(
                l.v());
        _stack.emplace_back(_after_first_pflatten{l0.get()});
        _stack.emplace_back(_call{&a});
      }
    } else if (std::holds_alternative<_after_first_map>(_popped)) {
      const LoopifyFlattenPairChildren::Plain::ptree &last =
          *std::get<_after_first_map>(_popped).last;
      _stack.pop_back();
      _stack.emplace_back(_after_second_pflatten{std::move(_result_map)});
      _stack.emplace_back(_call{&last});
    } else if (std::holds_alternative<_after_second_pflatten>(_popped)) {
      auto [map_cs] = std::move(std::get<_after_second_pflatten>(_popped));
      _stack.pop_back();
      _result = map_cs.template concat<uint64_t>().app(std::move(_result));
    } else if (std::holds_alternative<_after_first_pflatten>(_popped)) {
      const List<LoopifyFlattenPairChildren::Plain::ptree> &l0 =
          *std::get<_after_first_pflatten>(_popped).l0;
      _stack.pop_back();
      _stack.emplace_back(_after_second_map{std::move(_result)});
      _stack.emplace_back(_call_map{&l0});
    } else {
      auto [pflatten_a] = std::move(std::get<_after_second_map>(_popped));
      _stack.pop_back();
      _result_map = List<List<uint64_t>>::cons(std::move(pflatten_a),
                                               std::move(_result_map));
    }
  }
  return _result;
}
