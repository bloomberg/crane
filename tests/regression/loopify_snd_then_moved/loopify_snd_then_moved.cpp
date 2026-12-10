#include "loopify_snd_then_moved.h"

uint64_t LoopifySndThenMoved::size(const LoopifySndThenMoved::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifySndThenMoved::tree *t;
  };

  struct _after_first_size {
    const LoopifySndThenMoved::tree *b;
  };

  struct _after_second_size {
    uint64_t size_a;
  };

  using _frame = std::variant<_call, _after_first_size, _after_second_size>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifySndThenMoved::tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifySndThenMoved::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[a, _, b] =
            std::get<LoopifySndThenMoved::tree::Node>(t.v());
        _stack.emplace_back(_after_first_size{b.get()});
        _stack.emplace_back(_call{a.get()});
      }
    } else if (std::holds_alternative<_after_first_size>(_popped)) {
      const LoopifySndThenMoved::tree &b =
          *std::get<_after_first_size>(_popped).b;
      _stack.pop_back();
      _stack.emplace_back(_after_second_size{_result});
      _stack.emplace_back(_call{&b});
    } else {
      auto [size_a] = std::move(std::get<_after_second_size>(_popped));
      _stack.pop_back();
      _result = size_a + (_result + 1);
    }
  }
  return _result;
}

std::pair<LoopifySndThenMoved::tree, List<uint64_t>>
LoopifySndThenMoved::build(uint64_t fuel, uint64_t n, const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    List<uint64_t> l;
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_first_build {
    uint64_t n;
    uint64_t f;
    uint64_t m;
  };

  struct _after_second_build {
    uint64_t x;
    std::pair<LoopifySndThenMoved::tree, List<uint64_t>> build_result;
  };

  using _frame = std::variant<_call, _after_first_build, _after_second_build>;
  std::pair<LoopifySndThenMoved::tree, List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{l, n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l, n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = std::make_pair(tree::leaf(), std::move(l));
      } else {
        uint64_t f = fuel - 1;
        if (n == 0) {
          _result = std::make_pair(tree::leaf(), std::move(l));
        } else {
          uint64_t m = n - 1;
          _stack.emplace_back(_after_first_build{n, f, m});
          _stack.emplace_back(_call{std::move(l), Nat::div2(n), f});
        }
      }
    } else if (std::holds_alternative<_after_first_build>(_popped)) {
      auto [n, f, m] = std::move(std::get<_after_first_build>(_popped));
      _stack.pop_back();
      std::pair<LoopifySndThenMoved::tree, List<uint64_t>> p =
          std::move(_result);
      auto &&_sv = p.second;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
        _result = std::make_pair(std::move(p.first), List<uint64_t>::nil());
      } else {
        const auto &[x, l1] = std::get<List<uint64_t>::Cons>(_sv.v());
        _stack.emplace_back(_after_second_build{x, p});
        _stack.emplace_back(
            _call{*l1, crane::saturating_sub<uint64_t>(m, Nat::div2(n)), f});
      }
    } else {
      auto [x, p] = std::move(std::get<_after_second_build>(_popped));
      _stack.pop_back();
      std::pair<LoopifySndThenMoved::tree, List<uint64_t>> q =
          std::move(_result);
      _result =
          std::make_pair(tree::node(std::move(p.first), x, std::move(q.first)),
                         std::move(q.second));
    }
  }
  return _result;
}

uint64_t Nat::div2(uint64_t n) {
  std::size_t _pending = 0;
  while (n != 0) {
    uint64_t n0 = n - 1;
    if (n0 == 0) {
      uint64_t _result = 0;
      while (_pending != 0) {
        ++_result;
        --_pending;
      }
      return _result;
    }
    uint64_t n_ = n0 - 1;
    ++_pending;
    n = n_;
  }
  uint64_t _result = 0;
  while (_pending != 0) {
    ++_result;
    --_pending;
  }
  return _result;
}
