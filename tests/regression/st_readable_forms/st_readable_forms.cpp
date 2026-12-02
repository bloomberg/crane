#include "st_readable_forms.h"

uint64_t pair_parts() {
  std::pair<uint64_t, uint64_t> r = std::make_pair(UINT64_C(3), UINT64_C(4));
  std::vector<std::pair<uint64_t, uint64_t>>
  a(2uz, std::make_pair(UINT64_C(5), UINT64_C(6)));
  auto [x, _] = r;
  auto [_, y] = a[1];
  return x + y;
}

uint64_t fib_step(uint64_t n) {
  uint64_t a = 0;
  uint64_t b = 1;
  // Tail recursion as a loop.
  while (n != 0) {
    uint64_t x = a;
    a = b;
    b = x + b;
    --n;
  }
  return a;
}

uint64_t add_at(std::span<const uint64_t> arr, uint64_t acc, uint64_t i) {
  uint64_t v = arr[i];
  return acc + v;
}

uint64_t sum_with() {
  std::shared_ptr<std::vector<uint64_t>> arr =
      std::make_shared<std::vector<uint64_t>>(4uz, UINT64_C(3));
  (*arr)[2] = UINT64_C(10);
  return ST::for_each_with<uint64_t, uint64_t>(
      ListDef::seq(0, 4), UINT64_C(0), [=, arr = std::move(arr)](uint64_t _x0,
                                                                 uint64_t _x1)
          -> uint64_t { return add_at(*arr, _x0, _x1); });
}

uint64_t count_back(std::span<uint64_t> arr, uint64_t k) {
  // Explicit stack for the non-tail recursion of count_back.
  struct _call {
    uint64_t k;
  };

  struct _after_count_back {
    uint64_t k;
    uint64_t k_;
  };

  using _frame = std::variant<_call, _after_count_back>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{k});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [k] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (k == 0) {
        _result = 0;
      } else {
        uint64_t k_ = k - 1;
        _stack.emplace_back(_after_count_back{k, k_});
        _stack.emplace_back(_call{k_});
      }
    } else {
      auto [k, k_] = std::move(std::get<_after_count_back>(_popped));
      _stack.pop_back();
      arr[k_ % UINT64_C(4)] = _result;
      _result = _result + k;
    }
  }
  return _result;
}

uint64_t run_count_back() {
  std::vector<uint64_t> arr(4uz, UINT64_C(0));
  return count_back(arr, 5);
}

uint64_t ignore_ref(const uint64_t *, uint64_t n) { return n + 1; }

uint64_t pass_view(uint64_t *r0) {
  *r0 = UINT64_C(2);
  return ignore_ref(r0, 4);
}

uint64_t unused_param() {
  uint64_t r0 = 0;
  return pass_view(&r0);
}

uint64_t STReadableForms::fib_step(uint64_t n) { return ::fib_step(n); }

List<uint64_t> ListDef::seq(uint64_t start, uint64_t len) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  while (len != 0) {
    auto _cell = List<uint64_t>::Cons(start, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    --len;
    ++start;
    continue;
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
