#include "st_array_locals.h"

void STArrayLocals::squares_from(std::span<uint64_t> arr, uint64_t i,
                                 uint64_t n) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  while (true) {
    if (n <= 0) {
      return;
    }
    uint64_t m = n - 1;
    arr[i] = (i * i);
    n = m;
    i = (i + 1);
  }
}

uint64_t STArrayLocals::sum_from(std::span<const uint64_t> arr, uint64_t i,
                                 uint64_t n) {
  // Explicit stack replaces the non-tail recursion of sum_from: _call frames
  // are pending calls, _after frames resume a caller.
  struct _call {
    uint64_t n;
    uint64_t i;
  };

  struct _after_sum_from_in_S {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum_from_in_S>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, i});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto _f = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      uint64_t n = _f.n;
      uint64_t i = _f.i;
      if (n <= 0) {
        _result = 0;
      } else {
        uint64_t m = n - 1;
        uint64_t x = arr[i];
        _stack.emplace_back(_after_sum_from_in_S{x});
        _stack.emplace_back(_call{m, (i + 1)});
      }
    } else {
      auto _f = std::move(std::get<_after_sum_from_in_S>(_popped));
      _stack.pop_back();
      uint64_t x = _f.x;
      _result = x + _result;
    }
  }
  return _result;
}

uint64_t STArrayLocals::sum_squares(uint64_t n) {
  std::vector<uint64_t> arr(static_cast<std::size_t>(n), UINT64_C(0));
  squares_from(arr, UINT64_C(0), n);
  return sum_from(arr, UINT64_C(0), n);
}

std::pair<uint64_t, List<uint64_t>>
STArrayLocals::reversed_sum(const List<uint64_t> &xs) {
  std::shared_ptr<std::vector<uint64_t>> arr = [&]() {
    if (std::holds_alternative<typename List<uint64_t>::Nil>(xs.v())) {
      return std::make_shared<std::vector<uint64_t>>();
    } else {
      const auto &[a0, a1] = std::get<typename List<uint64_t>::Cons>(xs.v());
      std::shared_ptr<std::vector<uint64_t>> arr =
          std::make_shared<std::vector<uint64_t>>(
              static_cast<std::size_t>(a1->length_onto(UINT64_C(1))), a0);
      ST::template write_from<uint64_t, uint64_t>(*arr, UINT64_C(1), *a1);
      return arr;
    }
  }();
  std::swap((*arr)[0],
            (*arr)[std::sub_sat<uint64_t>(xs.length(), UINT64_C(1))]);
  uint64_t s = sum_from(std::as_const(*arr), UINT64_C(0), xs.length());
  return std::make_pair(
      s, ST::template array_to_list<uint64_t, uint64_t>(std::as_const(*arr)));
}

std::shared_ptr<std::vector<uint64_t>> STArrayLocals::make_filled(uint64_t n,
                                                                  uint64_t v) {
  return std::make_shared<std::vector<uint64_t>>(static_cast<std::size_t>(n),
                                                 v);
}

List<uint64_t> STArrayLocals::escaped(uint64_t n) {
  std::shared_ptr<std::vector<uint64_t>> arr = make_filled(n, UINT64_C(7));
  (*arr)[UINT64_C(0)] = UINT64_C(1);
  std::swap((*arr)[0], (*arr)[std::sub_sat(n, UINT64_C(1))]);
  return ST::template array_to_list<uint64_t, uint64_t>(std::as_const(*arr));
}

uint64_t STArrayLocals::aliased(uint64_t n) {
  std::vector<uint64_t> a(static_cast<std::size_t>(n), UINT64_C(0));
  a[UINT64_C(0)] = UINT64_C(9);
  return a[0];
}

uint64_t STArrayLocals::captured(uint64_t n, const List<uint64_t> &xs) {
  std::shared_ptr<std::vector<uint64_t>> arr =
      std::make_shared<std::vector<uint64_t>>(static_cast<std::size_t>(n),
                                              UINT64_C(0));
  ST::template for_each_with<uint64_t, std::monostate>(
      xs, std::monostate{}, [=](std::monostate, uint64_t x) {
        (*arr)[x] = UINT64_C(1);
        return std::monostate{};
      });
  return sum_from(std::as_const(*arr), UINT64_C(0), n);
}

std::pair<uint64_t, uint64_t> STArrayLocals::nested(uint64_t n) {
  std::shared_ptr<std::vector<uint64_t>> inner0 =
      std::make_shared<std::vector<uint64_t>>(static_cast<std::size_t>(n),
                                              UINT64_C(1));
  std::shared_ptr<std::vector<uint64_t>> inner1 =
      std::make_shared<std::vector<uint64_t>>(static_cast<std::size_t>(n),
                                              UINT64_C(2));
  List<std::shared_ptr<std::vector<uint64_t>>> _lc1_xs =
      List<std::shared_ptr<std::vector<uint64_t>>>::cons(
          inner1, List<std::shared_ptr<std::vector<uint64_t>>>::nil());
  std::shared_ptr<std::vector<std::shared_ptr<std::vector<uint64_t>>>> _lc1_arr =
      std::make_shared<std::vector<std::shared_ptr<std::vector<uint64_t>>>>(
          static_cast<std::size_t>(_lc1_xs.length_onto(UINT64_C(1))), inner0);
  ST::template write_from<void, std::shared_ptr<std::vector<uint64_t>>>(
      *_lc1_arr, UINT64_C(1), std::move(_lc1_xs));
  std::shared_ptr<std::vector<std::shared_ptr<std::vector<uint64_t>>>> outer =
      std::move(_lc1_arr);
  std::shared_ptr<std::vector<uint64_t>> x = std::as_const(*outer)[1];
  (*x)[UINT64_C(0)] = UINT64_C(5);
  std::shared_ptr<std::vector<uint64_t>> y = std::as_const(*outer)[1];
  uint64_t a = std::as_const(*y)[0];
  uint64_t b = std::as_const(*inner1)[0];
  return std::make_pair(a, b);
}
