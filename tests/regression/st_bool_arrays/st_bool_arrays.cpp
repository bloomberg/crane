#include "st_bool_arrays.h"

uint64_t STBoolArrays::count_true(std::span<const bool> arr, uint64_t i,
                                  uint64_t n) {
  // Explicit stack for the non-tail recursion of count_true.
  struct _call {
    uint64_t n;
    uint64_t i;
  };

  struct _after_count_true {
    bool b;
  };

  using _frame = std::variant<_call, _after_count_true>;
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
        bool b = arr[i];
        _stack.emplace_back(_after_count_true{b});
        _stack.emplace_back(_call{m, i + 1});
      }
    } else {
      auto [b] = std::move(std::get<_after_count_true>(_popped));
      _stack.pop_back();
      _result = (b ? _result + 1 : _result);
    }
  }
  return _result;
}

void STBoolArrays::set_from(std::span<bool> arr, uint64_t i, uint64_t n) {
  // Tail recursion as a loop.
  while (n != 0) {
    arr[i] = true;
    --n;
    ++i;
  }
}

void STBoolArrays::ping_pong(std::span<bool> a, std::span<bool> b, uint64_t n) {
  // Tail recursion as a loop.
  std::span<bool> cur_b = b;
  std::span<bool> cur_a = a;
  while (n != 0) {
    cur_a[n] = true;
    std::span<bool> _next_b = cur_a;
    std::span<bool> _next_a = cur_b;
    --n;
    cur_b = std::move(_next_b);
    cur_a = std::move(_next_a);
  }
  cur_a[0] = true;
}

void STBoolArrays::ping_pong_nat(std::span<uint64_t> a, std::span<uint64_t> b,
                                 uint64_t n) {
  // Tail recursion as a loop.
  std::span<uint64_t> cur_b = b;
  std::span<uint64_t> cur_a = a;
  while (n != 0) {
    cur_a[n] = UINT64_C(1);
    std::span<uint64_t> _next_b = cur_a;
    std::span<uint64_t> _next_a = cur_b;
    --n;
    cur_b = std::move(_next_b);
    cur_a = std::move(_next_a);
  }
  cur_a[0] = UINT64_C(1);
}

void STBoolArrays::mark_all(std::shared_ptr<std::valarray<bool>> arr,
                            const List<uint64_t> &xs) {
  ST::for_each_with<uint64_t, std::monostate>(
      xs, std::monostate{},
      [=, arr = std::move(arr)](std::monostate, uint64_t x) {
        (*arr)[x] = true;
        return std::monostate{};
      });
}

void STBoolArrays::through_alias(std::span<bool> arr) { arr[1] = true; }

std::shared_ptr<std::valarray<bool>>
STBoolArrays::flip_keep(const std::shared_ptr<std::valarray<bool>> &arr,
                        uint64_t i) {
  bool b = (*arr)[i];
  (*arr)[i] = !b;
  return arr;
}

std::pair<std::pair<List<bool>, List<bool>>, uint64_t>
STBoolArrays::bools(uint64_t n) {
  std::valarray<bool> a(false, static_cast<std::size_t>(n));
  std::shared_ptr<std::valarray<bool>> b =
      std::make_shared<std::valarray<bool>>(false, static_cast<std::size_t>(n));
  ping_pong(a, *b, 3);
  mark_all(b, List<uint64_t>::cons(UINT64_C(4), List<uint64_t>::nil()));
  through_alias(a);
  set_from(a, 5, 1);
  std::shared_ptr<std::valarray<bool>> c = flip_keep(b, 0);
  (*c)[6] = true;
  std::swap((*c)[0], (*c)[6]);
  uint64_t k = count_true(a, 0, n);
  List<bool> la = ST::array_to_list<bool>(a);
  return std::make_pair(
      std::make_pair(std::move(la), ST::array_to_list<bool>(*b)), k);
}

std::pair<std::pair<uint64_t, List<uint64_t>>, List<uint64_t>>
STBoolArrays::nats(uint64_t n) {
  std::vector<uint64_t> a(4uz, UINT64_C(0));
  std::vector<uint64_t> b(4uz, UINT64_C(0));
  ping_pong_nat(a, b, 3);
  std::vector<uint64_t> c(3uz, n);
  uint64_t x = first<uint64_t>(c);
  List<uint64_t> la = ST::array_to_list<uint64_t>(a);
  return std::make_pair(std::make_pair(x, std::move(la)),
                        ST::array_to_list<uint64_t>(b));
}
