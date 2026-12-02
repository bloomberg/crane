#include "st_array_locals.h"

void STArrayLocals::squares_from(std::span<uint64_t> arr, uint64_t i,
                                 uint64_t n) {
  // Tail recursion as a loop.
  while (n != 0) {
    arr[i] = i * i;
    --n;
    ++i;
  }
}

uint64_t STArrayLocals::sum_from(std::span<const uint64_t> arr, uint64_t i,
                                 uint64_t n) {
  // Explicit stack for the non-tail recursion of sum_from.
  struct _call {
    uint64_t n;
    uint64_t i;
  };

  struct _after_sum_from {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum_from>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, i});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, i] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = 0;
      } else {
        uint64_t m = n - 1;
        uint64_t x = arr[i];
        _stack.emplace_back(_after_sum_from{x});
        _stack.emplace_back(_call{m, i + 1});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum_from>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

uint64_t STArrayLocals::sum_squares(uint64_t n) {
  std::vector<uint64_t> arr(static_cast<std::size_t>(n), UINT64_C(0));
  squares_from(arr, 0, n);
  return sum_from(arr, 0, n);
}

std::pair<uint64_t, List<uint64_t>>
STArrayLocals::reversed_sum(const List<uint64_t> &xs) {
  std::shared_ptr<std::vector<uint64_t>> arr = ST::array_of_list<uint64_t>(xs);
  std::swap((*arr)[0],
            (*arr)[std::sub_sat<uint64_t>(xs.length(), UINT64_C(1))]);
  uint64_t s = sum_from(*arr, 0, xs.length());
  return std::make_pair(s, ST::array_to_list<uint64_t>(*arr));
}

std::shared_ptr<std::vector<uint64_t>> STArrayLocals::make_filled(uint64_t n,
                                                                  uint64_t v) {
  return std::make_shared<std::vector<uint64_t>>(static_cast<std::size_t>(n),
                                                 v);
}

List<uint64_t> STArrayLocals::escaped(uint64_t n) {
  std::shared_ptr<std::vector<uint64_t>> arr = make_filled(n, 7);
  (*arr)[0] = UINT64_C(1);
  std::swap((*arr)[0], (*arr)[std::sub_sat(n, UINT64_C(1))]);
  return ST::array_to_list<uint64_t>(*arr);
}

uint64_t STArrayLocals::aliased(uint64_t n) {
  std::vector<uint64_t> a(static_cast<std::size_t>(n), UINT64_C(0));
  a[0] = UINT64_C(9);
  return a[0];
}

uint64_t STArrayLocals::captured(uint64_t n, const List<uint64_t> &xs) {
  std::shared_ptr<std::vector<uint64_t>> arr =
      std::make_shared<std::vector<uint64_t>>(static_cast<std::size_t>(n),
                                              UINT64_C(0));
  ST::for_each_with<uint64_t, std::monostate>(xs, std::monostate{},
                                              [=](std::monostate, uint64_t x) {
                                                (*arr)[x] = UINT64_C(1);
                                                return std::monostate{};
                                              });
  return sum_from(*arr, 0, n);
}

std::pair<uint64_t, uint64_t> STArrayLocals::nested(uint64_t n) {
  std::shared_ptr<std::vector<uint64_t>> inner0 =
      std::make_shared<std::vector<uint64_t>>(static_cast<std::size_t>(n),
                                              UINT64_C(1));
  std::shared_ptr<std::vector<uint64_t>> inner1 =
      std::make_shared<std::vector<uint64_t>>(static_cast<std::size_t>(n),
                                              UINT64_C(2));
  std::shared_ptr<std::vector<std::shared_ptr<std::vector<uint64_t>>>> outer =
      ST::array_of_list<std::shared_ptr<std::vector<uint64_t>>>(
          List<std::shared_ptr<std::vector<uint64_t>>>::cons(
              std::move(inner0),
              List<std::shared_ptr<std::vector<uint64_t>>>::cons(
                  inner1,
                  List<std::shared_ptr<std::vector<uint64_t>>>::nil())));
  std::shared_ptr<std::vector<uint64_t>> x = (*outer)[1];
  (*x)[0] = UINT64_C(5);
  std::shared_ptr<std::vector<uint64_t>> y = (*outer)[1];
  uint64_t a = (*y)[0];
  uint64_t b = (*inner1)[0];
  return std::make_pair(a, b);
}
