#include "loopify_boxed_rose_fold.h"

uint64_t LoopifyBoxedRoseFold::sum(const LoopifyBoxedRoseFold::rose &r) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyBoxedRoseFold::rose *r;
  };

  struct _call_fold_left {
    uint64_t a0;
    const List<LoopifyBoxedRoseFold::rose> *l;
  };

  struct _after_first_sum {
    uint64_t a0;
    const List<LoopifyBoxedRoseFold::rose> *l0;
  };

  using _frame = std::variant<_call, _call_fold_left, _after_first_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&r});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyBoxedRoseFold::rose &r = *std::get<_call>(_popped).r;
      _stack.pop_back();
      const auto &[n, ks] = std::get<LoopifyBoxedRoseFold::rose::R>(r.v());
      _stack.emplace_back(_call_fold_left{n, ks.get()});
    } else if (std::holds_alternative<_call_fold_left>(_popped)) {
      const List<LoopifyBoxedRoseFold::rose> &l =
          *std::get<_call_fold_left>(_popped).l;
      auto [a0, _] = std::move(std::get<_call_fold_left>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyBoxedRoseFold::rose>::Nil>(l.v())) {
        _result = a0;
      } else {
        const auto &[b, l0] =
            std::get<List<LoopifyBoxedRoseFold::rose>::Cons>(l.v());
        _stack.emplace_back(_after_first_sum{a0, l0.get()});
        _stack.emplace_back(_call{&crane::unbox(b)});
      }
    } else {
      const List<LoopifyBoxedRoseFold::rose> &l0 =
          *std::get<_after_first_sum>(_popped).l0;
      auto [a0, _] = std::move(std::get<_after_first_sum>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call_fold_left{a0 + _result, &l0});
    }
  }
  return _result;
}

LoopifyBoxedRoseFold::rose
LoopifyBoxedRoseFold::mirror(const LoopifyBoxedRoseFold::rose &r) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyBoxedRoseFold::rose *r;
  };

  struct _call_map {
    const List<LoopifyBoxedRoseFold::rose> *l;
  };

  struct _after_map {
    uint64_t n;
  };

  struct _after_first_mirror {
    const List<LoopifyBoxedRoseFold::rose> *l0;
  };

  struct _after_second_map {
    LoopifyBoxedRoseFold::rose mirror_result;
  };

  using _frame = std::variant<_call, _call_map, _after_map, _after_first_mirror,
                              _after_second_map>;
  LoopifyBoxedRoseFold::rose _result{};
  List<LoopifyBoxedRoseFold::rose> _result_map{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&r});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyBoxedRoseFold::rose &r = *std::get<_call>(_popped).r;
      _stack.pop_back();
      const auto &[n, ks] = std::get<LoopifyBoxedRoseFold::rose::R>(r.v());
      _stack.emplace_back(_after_map{n});
      _stack.emplace_back(_call_map{ks.get()});
    } else if (std::holds_alternative<_call_map>(_popped)) {
      const List<LoopifyBoxedRoseFold::rose> &l =
          *std::get<_call_map>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyBoxedRoseFold::rose>::Nil>(l.v())) {
        _result_map = List<LoopifyBoxedRoseFold::rose>::nil();
      } else {
        const auto &[a, l0] =
            std::get<List<LoopifyBoxedRoseFold::rose>::Cons>(l.v());
        _stack.emplace_back(_after_first_mirror{l0.get()});
        _stack.emplace_back(_call{&crane::unbox(a)});
      }
    } else if (std::holds_alternative<_after_map>(_popped)) {
      auto [n] = std::move(std::get<_after_map>(_popped));
      _stack.pop_back();
      _result = rose::r(n, _result_map.rev());
    } else if (std::holds_alternative<_after_first_mirror>(_popped)) {
      const List<LoopifyBoxedRoseFold::rose> &l0 =
          *std::get<_after_first_mirror>(_popped).l0;
      _stack.pop_back();
      _stack.emplace_back(_after_second_map{std::move(_result)});
      _stack.emplace_back(_call_map{&l0});
    } else {
      auto [mirror_result] = std::move(std::get<_after_second_map>(_popped));
      _stack.pop_back();
      _result_map = List<LoopifyBoxedRoseFold::rose>::cons(
          std::move(mirror_result), std::move(_result_map));
    }
  }
  return _result;
}

uint64_t LoopifyBoxedRoseFold::size(const LoopifyBoxedRoseFold::rose &r) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyBoxedRoseFold::rose *r;
  };

  struct _call_go {
    const List<LoopifyBoxedRoseFold::rose> *l;
  };

  struct _after_go {};

  struct _after_first_size {
    const List<LoopifyBoxedRoseFold::rose> *q;
  };

  struct _after_second_go {
    uint64_t size_result;
  };

  using _frame = std::variant<_call, _call_go, _after_go, _after_first_size,
                              _after_second_go>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&r});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyBoxedRoseFold::rose &r = *std::get<_call>(_popped).r;
      _stack.pop_back();
      const auto &[_, ks] = std::get<LoopifyBoxedRoseFold::rose::R>(r.v());
      _stack.emplace_back(_after_go{});
      _stack.emplace_back(_call_go{ks.get()});
    } else if (std::holds_alternative<_call_go>(_popped)) {
      const List<LoopifyBoxedRoseFold::rose> &l =
          *std::get<_call_go>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyBoxedRoseFold::rose>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, q] =
            std::get<List<LoopifyBoxedRoseFold::rose>::Cons>(l.v());
        _stack.emplace_back(_after_first_size{q.get()});
        _stack.emplace_back(_call{&crane::unbox(x)});
      }
    } else if (std::holds_alternative<_after_go>(_popped)) {
      _stack.pop_back();
      ++_result;
    } else if (std::holds_alternative<_after_first_size>(_popped)) {
      const List<LoopifyBoxedRoseFold::rose> &q =
          *std::get<_after_first_size>(_popped).q;
      _stack.pop_back();
      _stack.emplace_back(_after_second_go{_result});
      _stack.emplace_back(_call_go{&q});
    } else {
      auto [size_result] = std::move(std::get<_after_second_go>(_popped));
      _stack.pop_back();
      _result = size_result + _result;
    }
  }
  return _result;
}
