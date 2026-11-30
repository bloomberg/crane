#include "st_bool_arrays.h"

/// Counts the true cells among n from i: reads through
/// std::span<const bool>.
uint64_t STBoolArrays::count_true(std::span<const bool> arr, uint64_t i,
                                  uint64_t n) {
  // Explicit stack replaces the non-tail recursion of count_true: _call frames
  // are pending calls, _after frames resume a caller.
  struct _call {
    uint64_t n;
    uint64_t i;
  };

  struct _after_count_true_in_S {
    bool b;
  };

  using _frame = std::variant<_call, _after_count_true_in_S>;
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
        bool b = arr[i];
        _stack.emplace_back(_after_count_true_in_S{b});
        _stack.emplace_back(_call{m, (i + 1)});
      }
    } else {
      auto _f = std::move(std::get<_after_count_true_in_S>(_popped));
      _stack.pop_back();
      bool b = _f.b;
      _result = (b ? (_result + 1) : _result);
    }
  }
  return _result;
}

/// Sets n cells from i: a tail-recursive write loop through
/// std::span<bool>.
void STBoolArrays::set_from(std::span<bool> arr, uint64_t i, uint64_t n) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  while (true) {
    if (n <= 0) {
      return;
    }
    uint64_t m = n - 1;
    arr[i] = true;
    n = m;
    i = (i + 1);
  }
}

/// Marks cell n of a, then cell n - 1 of b, then of a ...
/// down to 0: a loop swapping its two arrays at every turn, so a loop
/// variable holding a view would be rebound.
void STBoolArrays::ping_pong(std::span<bool> a, std::span<bool> b, uint64_t n) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  std::span<bool> _loop_b = b;
  std::span<bool> _loop_a = a;
  while (true) {
    if (n <= 0) {
      _loop_a[UINT64_C(0)] = true;
      return;
    }
    uint64_t m = n - 1;
    _loop_a[n] = true;
    std::span<bool> _next_b = _loop_a;
    std::span<bool> _next_a = _loop_b;
    n = m;
    _loop_b = std::move(_next_b);
    _loop_a = std::move(_next_a);
  }
}

/// ping_pong over arrays of nats, viewed by std::span.
void STBoolArrays::ping_pong_nat(std::span<uint64_t> a, std::span<uint64_t> b,
                                 uint64_t n) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  std::span<uint64_t> _loop_b = b;
  std::span<uint64_t> _loop_a = a;
  while (true) {
    if (n <= 0) {
      _loop_a[UINT64_C(0)] = UINT64_C(1);
      return;
    }
    uint64_t m = n - 1;
    _loop_a[n] = UINT64_C(1);
    std::span<uint64_t> _next_b = _loop_a;
    std::span<uint64_t> _next_a = _loop_b;
    n = m;
    _loop_b = std::move(_next_b);
    _loop_a = std::move(_next_a);
  }
}

/// Marks each cell xs names, through a closure.
void STBoolArrays::mark_all(std::shared_ptr<std::valarray<bool>> arr,
                            const List<uint64_t> &xs) {
  {
    ST::template for_each_with<uint64_t, std::monostate>(
        xs, std::monostate{},
        [=, arr = std::move(arr)](std::monostate, uint64_t x) {
          (*arr)[x] = true;
          return std::monostate{};
        });
  }
}

/// Writes through an alias of its array.
void STBoolArrays::through_alias(std::span<bool> arr) {
  arr[UINT64_C(1)] = true;
}

/// Flips cell i and returns the array, which escapes: it stays
/// shared.
std::shared_ptr<std::valarray<bool>>
STBoolArrays::flip_keep(const std::shared_ptr<std::valarray<bool>> &arr,
                        uint64_t i) {
  bool b = std::as_const(*arr)[i];
  (*arr)[i] = !(b);
  return arr;
}

/// Drives every shape over two arrays of n cells.
std::pair<std::pair<List<bool>, List<bool>>, uint64_t>
STBoolArrays::bools(uint64_t n) {
  std::valarray<bool> a(false, static_cast<std::size_t>(n));
  std::shared_ptr<std::valarray<bool>> b =
      crane::st::make_filled<std::shared_ptr<std::valarray<bool>>>(
          static_cast<std::size_t>(n), false);
  ping_pong(a, *b, UINT64_C(3));
  mark_all(b, List<uint64_t>::cons(UINT64_C(4), List<uint64_t>::nil()));
  through_alias(a);
  set_from(a, UINT64_C(5), UINT64_C(1));
  std::shared_ptr<std::valarray<bool>> c = flip_keep(b, UINT64_C(0));
  (*c)[UINT64_C(6)] = true;
  std::swap((*c)[0], (*c)[6]);
  uint64_t k = count_true(a, UINT64_C(0), n);
  List<bool> la = crane::st::elems<List<bool>>(a);
  List<bool> lb = crane::st::elems<List<bool>>(std::as_const(*b));
  return std::make_pair(std::make_pair(std::move(la), std::move(lb)), k);
}

/// first at nat, and ping_pong_nat.
std::pair<std::pair<uint64_t, List<uint64_t>>, List<uint64_t>>
STBoolArrays::nats(uint64_t n) {
  std::vector<uint64_t> a(4uz, UINT64_C(0));
  std::vector<uint64_t> b(4uz, UINT64_C(0));
  ping_pong_nat(a, b, UINT64_C(3));
  std::vector<uint64_t> c(3uz, n);
  uint64_t x = first<uint64_t>(c);
  List<uint64_t> la = crane::st::elems<List<uint64_t>>(a);
  List<uint64_t> lb = crane::st::elems<List<uint64_t>>(b);
  return std::make_pair(std::make_pair(x, std::move(la)), std::move(lb));
}
