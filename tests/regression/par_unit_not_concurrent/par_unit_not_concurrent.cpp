#include "par_unit_not_concurrent.h"

uint64_t ParUnitNotConcurrent::sum(const ParUnitNotConcurrent::tree &t) {
  // Explicit stack for the non-tail recursion of sum.
  struct _call {
    const ParUnitNotConcurrent::tree *t;
  };

  struct _after_first_sum {
    uint64_t x;
    const ParUnitNotConcurrent::tree *r;
  };

  struct _after_second_sum {
    uint64_t x;
    uint64_t sum_l;
  };

  using _frame = std::variant<_call, _after_first_sum, _after_second_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (crane::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(crane::get<_call>(_popped));
      _stack.pop_back();
      const ParUnitNotConcurrent::tree &t = *t_ptr;
      if (crane::holds_alternative<ParUnitNotConcurrent::tree::Leaf>(t.v())) {
        _result = 0;
      } else {
        const auto &[l, x, r] =
            crane::get<ParUnitNotConcurrent::tree::Node>(t.v());
        _stack.emplace_back(_after_first_sum{x, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (crane::holds_alternative<_after_first_sum>(_popped)) {
      auto [x, r_ptr] = std::move(crane::get<_after_first_sum>(_popped));
      _stack.pop_back();
      const ParUnitNotConcurrent::tree &r = *r_ptr;
      _stack.emplace_back(_after_second_sum{x, _result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [x, sum_l] = std::move(crane::get<_after_second_sum>(_popped));
      _stack.pop_back();
      _result = sum_l + x + _result;
    }
  }
  return _result;
}

ParUnitNotConcurrent::tree ParUnitNotConcurrent::mk(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<ParUnitNotConcurrent::tree> _root{};
  crane::shared_box<ParUnitNotConcurrent::tree> *_write = nullptr;
  while (n != 0) {
    auto _cell = ParUnitNotConcurrent::tree::Node(
        nullptr, n,
        crane::shared_box<ParUnitNotConcurrent::tree>::make(tree::leaf()));
    ParUnitNotConcurrent::tree &_node = _write
        ? *(*_write = crane::shared_box<ParUnitNotConcurrent::tree>::make(
                std::move(_cell)))
        : _root.emplace(std::move(_cell));
    _write = &crane::get<ParUnitNotConcurrent::tree::Node>(_node.v_mut()).a0;
    --n;
    continue;
  }
  auto _value = tree::leaf();
  (_write ? *(*_write = crane::shared_box<ParUnitNotConcurrent::tree>::make(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

ParUnitNotConcurrent::tree
ParUnitNotConcurrent::mirror(const ParUnitNotConcurrent::tree &t) {
  // Explicit stack for the non-tail recursion of mirror.
  struct _call {
    const ParUnitNotConcurrent::tree *t;
  };

  struct _after_first_mirror {
    const ParUnitNotConcurrent::tree *l;
    uint64_t x;
  };

  struct _after_second_mirror {
    uint64_t x;
    ParUnitNotConcurrent::tree mirror_r;
  };

  using _frame = std::variant<_call, _after_first_mirror, _after_second_mirror>;
  ParUnitNotConcurrent::tree _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (crane::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(crane::get<_call>(_popped));
      _stack.pop_back();
      const ParUnitNotConcurrent::tree &t = *t_ptr;
      if (crane::holds_alternative<ParUnitNotConcurrent::tree::Leaf>(t.v())) {
        _result = tree::leaf();
      } else {
        const auto &[l, x, r] =
            crane::get<ParUnitNotConcurrent::tree::Node>(t.v());
        _stack.emplace_back(_after_first_mirror{l.get(), x});
        _stack.emplace_back(_call{r.get()});
      }
    } else if (crane::holds_alternative<_after_first_mirror>(_popped)) {
      auto [l_ptr, x] = std::move(crane::get<_after_first_mirror>(_popped));
      _stack.pop_back();
      const ParUnitNotConcurrent::tree &l = *l_ptr;
      _stack.emplace_back(_after_second_mirror{x, std::move(_result)});
      _stack.emplace_back(_call{&l});
    } else {
      auto [x, mirror_r] = std::move(crane::get<_after_second_mirror>(_popped));
      _stack.pop_back();
      _result = tree::node(std::move(mirror_r), x, std::move(_result));
    }
  }
  return _result;
}

uint64_t ParUnitNotConcurrent::churn(uint64_t k,
                                     const ParUnitNotConcurrent::tree &t) {
  // Tail recursion as a loop.
  ParUnitNotConcurrent::tree cur_t = t;
  while (k != 0) {
    cur_t = mirror(cur_t);
    --k;
  }
  return sum(cur_t);
}

uint64_t ParUnitNotConcurrent::work(uint64_t k) {
  return churn(k, shared) + sum(mk(3000));
}

uint64_t ParUnitNotConcurrent::race(uint64_t k) {
  std::shared_future<uint64_t> a =
      std::async(std::launch::async, work, k).share();
  std::shared_future<uint64_t> b =
      std::async(std::launch::async, work, k).share();
  std::shared_future<uint64_t> c =
      std::async(std::launch::async, work, k).share();
  std::shared_future<uint64_t> d =
      std::async(std::launch::async, work, k).share();
  uint64_t x = a.get();
  uint64_t y = b.get();
  uint64_t z = c.get();
  uint64_t w = d.get();
  return x + y + z + w;
}
