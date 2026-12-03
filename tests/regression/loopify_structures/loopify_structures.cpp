#include "loopify_structures.h"

uint64_t LoopifyStructures::sum_nested_list_fuel(
    uint64_t fuel, const List<LoopifyStructures::nested> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<LoopifyStructures::nested> *l;
    uint64_t fuel;
  };

  struct _after_sum_nested_list_fuel {
    uint64_t x;
  };

  struct _after_first_sum_nested_list_fuel {
    uint64_t f;
    const List<LoopifyStructures::nested> *rest;
  };

  struct _after_second_sum_nested_list_fuel {
    uint64_t sum_nested_list_fuel_result;
  };

  using _frame = std::variant<_call, _after_sum_nested_list_fuel,
                              _after_first_sum_nested_list_fuel,
                              _after_second_sum_nested_list_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<LoopifyStructures::nested> &l = *std::get<_call>(_popped).l;
      auto [_, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = 0;
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<List<LoopifyStructures::nested>::Nil>(l.v())) {
          _result = 0;
        } else {
          const auto &[item, rest] =
              std::get<List<LoopifyStructures::nested>::Cons>(l.v());
          if (std::holds_alternative<LoopifyStructures::nested::Elem>(item.v())) {
            const auto &[x] =
                std::get<LoopifyStructures::nested::Elem>(item.v());
            _stack.emplace_back(_after_sum_nested_list_fuel{x});
            _stack.emplace_back(_call{rest.get(), f});
          } else {
            const auto &[lst] =
                std::get<LoopifyStructures::nested::NList>(item.v());
            _stack.emplace_back(
                _after_first_sum_nested_list_fuel{f, rest.get()});
            _stack.emplace_back(_call{lst.get(), f});
          }
        }
      }
    } else if (std::holds_alternative<_after_sum_nested_list_fuel>(_popped)) {
      auto [x] = std::move(std::get<_after_sum_nested_list_fuel>(_popped));
      _stack.pop_back();
      _result = x + _result;
    } else if (std::holds_alternative<_after_first_sum_nested_list_fuel>(
                   _popped)) {
      const List<LoopifyStructures::nested> &rest =
          *std::get<_after_first_sum_nested_list_fuel>(_popped).rest;
      auto [f, _] =
          std::move(std::get<_after_first_sum_nested_list_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_sum_nested_list_fuel{_result});
      _stack.emplace_back(_call{&rest, f});
    } else {
      auto [sum_nested_list_fuel_result] =
          std::move(std::get<_after_second_sum_nested_list_fuel>(_popped));
      _stack.pop_back();
      _result = sum_nested_list_fuel_result + _result;
    }
  }
  return _result;
}

uint64_t LoopifyStructures::depth_nested_list_fuel(
    uint64_t fuel, const List<LoopifyStructures::nested> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<LoopifyStructures::nested> *l;
    uint64_t fuel;
  };

  struct _after_depth_nested_list_fuel {};

  struct _after_first_depth_nested_list_fuel {
    uint64_t f;
    const List<LoopifyStructures::nested> *rest;
  };

  struct _after_second_depth_nested_list_fuel {
    uint64_t d;
  };

  using _frame = std::variant<_call, _after_depth_nested_list_fuel,
                              _after_first_depth_nested_list_fuel,
                              _after_second_depth_nested_list_fuel>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<LoopifyStructures::nested> &l = *std::get<_call>(_popped).l;
      auto [_, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = 0;
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<List<LoopifyStructures::nested>::Nil>(l.v())) {
          _result = 0;
        } else {
          const auto &[item, rest] =
              std::get<List<LoopifyStructures::nested>::Cons>(l.v());
          if (std::holds_alternative<LoopifyStructures::nested::Elem>(item.v())) {
            _stack.emplace_back(_after_depth_nested_list_fuel{});
            _stack.emplace_back(_call{rest.get(), f});
          } else {
            const auto &[lst] =
                std::get<LoopifyStructures::nested::NList>(item.v());
            _stack.emplace_back(
                _after_first_depth_nested_list_fuel{f, rest.get()});
            _stack.emplace_back(_call{lst.get(), f});
          }
        }
      }
    } else if (std::holds_alternative<_after_depth_nested_list_fuel>(_popped)) {
      _stack.pop_back();
      uint64_t rest_max = _result;
      if (0 <= rest_max) {
        _result = rest_max;
      } else {
        _result = 0;
      }
    } else if (std::holds_alternative<_after_first_depth_nested_list_fuel>(
                   _popped)) {
      const List<LoopifyStructures::nested> &rest =
          *std::get<_after_first_depth_nested_list_fuel>(_popped).rest;
      auto [f, _] =
          std::move(std::get<_after_first_depth_nested_list_fuel>(_popped));
      _stack.pop_back();
      uint64_t d = _result + 1;
      _stack.emplace_back(_after_second_depth_nested_list_fuel{d});
      _stack.emplace_back(_call{&rest, f});
    } else {
      auto [d] =
          std::move(std::get<_after_second_depth_nested_list_fuel>(_popped));
      _stack.pop_back();
      uint64_t rest_max = _result;
      if (d <= rest_max) {
        _result = rest_max;
      } else {
        _result = d;
      }
    }
  }
  return _result;
}

List<uint64_t> LoopifyStructures::flatten_nested_list_fuel(
    uint64_t fuel, const List<LoopifyStructures::nested> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<LoopifyStructures::nested> *l;
    uint64_t fuel;
  };

  struct _after_flatten_nested_list_fuel {
    uint64_t x;
  };

  struct _after_first_flatten_nested_list_fuel {
    uint64_t f;
    const List<LoopifyStructures::nested> *rest;
  };

  struct _after_second_flatten_nested_list_fuel {
    List<uint64_t> flatten_nested_list_fuel_result;
  };

  using _frame = std::variant<_call, _after_flatten_nested_list_fuel,
                              _after_first_flatten_nested_list_fuel,
                              _after_second_flatten_nested_list_fuel>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<LoopifyStructures::nested> &l = *std::get<_call>(_popped).l;
      auto [_, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = List<uint64_t>::nil();
      } else {
        uint64_t f = fuel - 1;
        if (std::holds_alternative<List<LoopifyStructures::nested>::Nil>(l.v())) {
          _result = List<uint64_t>::nil();
        } else {
          const auto &[item, rest] =
              std::get<List<LoopifyStructures::nested>::Cons>(l.v());
          if (std::holds_alternative<LoopifyStructures::nested::Elem>(item.v())) {
            const auto &[x] =
                std::get<LoopifyStructures::nested::Elem>(item.v());
            _stack.emplace_back(_after_flatten_nested_list_fuel{x});
            _stack.emplace_back(_call{rest.get(), f});
          } else {
            const auto &[lst] =
                std::get<LoopifyStructures::nested::NList>(item.v());
            _stack.emplace_back(
                _after_first_flatten_nested_list_fuel{f, rest.get()});
            _stack.emplace_back(_call{lst.get(), f});
          }
        }
      }
    } else if (std::holds_alternative<_after_flatten_nested_list_fuel>(_popped)) {
      auto [x] = std::move(std::get<_after_flatten_nested_list_fuel>(_popped));
      _stack.pop_back();
      _result = List<uint64_t>::cons(x, std::move(_result));
    } else if (std::holds_alternative<_after_first_flatten_nested_list_fuel>(
                   _popped)) {
      const List<LoopifyStructures::nested> &rest =
          *std::get<_after_first_flatten_nested_list_fuel>(_popped).rest;
      auto [f, _] =
          std::move(std::get<_after_first_flatten_nested_list_fuel>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_second_flatten_nested_list_fuel{std::move(_result)});
      _stack.emplace_back(_call{&rest, f});
    } else {
      auto [flatten_nested_list_fuel_result] =
          std::move(std::get<_after_second_flatten_nested_list_fuel>(_popped));
      _stack.pop_back();
      _result = flatten_nested_list_fuel_result.app(std::move(_result));
    }
  }
  return _result;
}

std::optional<uint64_t>
LoopifyStructures::find_first_some(const List<std::optional<uint64_t>> &l) {
  const List<std::optional<uint64_t>> *cur_l = &l;
  while (const auto *c =
             std::get_if<List<std::optional<uint64_t>>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    if (x.has_value()) {
      const uint64_t &v = *x;
      return std::make_optional<uint64_t>(v);
    }
    cur_l = xs.get();
  }
  return std::optional<uint64_t>();
}
