#include "st_quicksort.h"

uint64_t lomuto_scan(std::span<uint64_t> arr, uint64_t pv, uint64_t,
                     uint64_t hi, uint64_t i, uint64_t s) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  while (true) {
    if (i < hi) {
      uint64_t v = arr[i];
      if (v <= pv) {
        std::swap(arr[i], arr[s]);
        s = (s + 1);
      }
      i = (i + 1);
    } else {
      return s;
    }
  }
}

uint64_t partition(std::span<uint64_t> arr, uint64_t lo, uint64_t hi,
                   uint64_t pividx) {
  uint64_t pv = arr[pividx];
  std::swap(arr[pividx], arr[hi]);
  uint64_t p = lomuto_scan(arr, pv, lo, hi, lo, lo);
  std::swap(arr[p], arr[hi]);
  return p;
}

void quicksort_ST(std::span<uint64_t> arr, uint64_t lo, uint64_t hi) {
  if (lo < hi) {
    uint64_t p = partition(arr, lo, hi, lo + std::sub_sat(hi, lo) / 2);
    quicksort_ST(arr, lo, std::sub_sat(p, UINT64_C(1)));
    quicksort_ST(arr, p + 1, hi);
  }
}

List<uint64_t> STQuicksort::quicksort_fun(const List<uint64_t> &x) {
  // Explicit stack replaces the non-tail recursion of quicksort_fun: _call
  // frames are pending calls, _after frames resume a caller.
  struct _call {
    List<uint64_t> x;
  };

  struct _after_quicksort_fun_in_Cons {
    uint64_t a0;
    std::shared_ptr<List<uint64_t>> a1;
  };

  struct _after_quicksort_fun_in_Cons_2 {
    uint64_t a0;
    List<uint64_t> _tmp2;
  };

  using _frame = std::variant<_call, _after_quicksort_fun_in_Cons,
                              _after_quicksort_fun_in_Cons_2>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto _f = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &x = _f.x;
      if (std::holds_alternative<typename List<uint64_t>::Nil>(x.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[a0, a1] = std::get<typename List<uint64_t>::Cons>(x.v());
        const List<uint64_t> &a1_value = *a1;
        _stack.emplace_back(_after_quicksort_fun_in_Cons{a0, a1});
        _stack.emplace_back(
            _call{a1_value.filter([=](uint64_t x0) { return x0 < a0; })});
      }
    } else if (std::holds_alternative<_after_quicksort_fun_in_Cons>(_popped)) {
      auto _f = std::move(std::get<_after_quicksort_fun_in_Cons>(_popped));
      _stack.pop_back();
      uint64_t a0 = _f.a0;
      std::shared_ptr<List<uint64_t>> a1 = std::move(_f.a1);
      const List<uint64_t> &a1_value = *a1;
      _stack.emplace_back(
          _after_quicksort_fun_in_Cons_2{a0, std::move(_result)});
      _stack.emplace_back(
          _call{a1_value.filter([=](uint64_t x0) { return a0 <= x0; })});
    } else {
      auto _f = std::move(std::get<_after_quicksort_fun_in_Cons_2>(_popped));
      _stack.pop_back();
      uint64_t a0 = _f.a0;
      _result =
          _f._tmp2.app(List<uint64_t>::cons(a0, List<uint64_t>::nil()).app(
              std::move(_result)));
    }
  }
  return _result;
}

List<uint64_t> STQuicksort::quicksort_ST_mine(const List<uint64_t> &xs) {
  if (std::holds_alternative<typename List<uint64_t>::Nil>(xs.v())) {
    return List<uint64_t>::nil();
  } else {
    std::shared_ptr<std::vector<uint64_t>> arr = [&]() {
      if (std::holds_alternative<typename List<uint64_t>::Nil>(xs.v())) {
        return std::make_shared<std::vector<uint64_t>>();
      } else {
        const auto &[a2, a3] = std::get<typename List<uint64_t>::Cons>(xs.v());
        std::shared_ptr<std::vector<uint64_t>> arr =
            std::make_shared<std::vector<uint64_t>>(
                static_cast<std::size_t>(a3->length_onto(UINT64_C(1))), a2);
        ST::template write_from<uint64_t, uint64_t>(*arr, UINT64_C(1), *a3);
        return arr;
      }
    }();
    quicksort_ST(*arr, UINT64_C(0),
                 std::sub_sat<uint64_t>(xs.length(), UINT64_C(1)));
    return ST::template array_to_list<uint64_t, uint64_t>(std::as_const(*arr));
  }
}

uint64_t STQuicksort::nth(uint64_t n, const List<uint64_t> &l,
                          uint64_t default0) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  const List<uint64_t> *_loop_l = &l;
  while (true) {
    if (n <= 0) {
      if (std::holds_alternative<typename List<uint64_t>::Nil>(_loop_l->v())) {
        return default0;
      } else {
        const auto &[a0, _] =
            std::get<typename List<uint64_t>::Cons>(_loop_l->v());
        return a0;
      }
    } else {
      uint64_t m = n - 1;
      if (std::holds_alternative<typename List<uint64_t>::Nil>(_loop_l->v())) {
        return default0;
      } else {
        const auto &[_, a10] =
            std::get<typename List<uint64_t>::Cons>(_loop_l->v());
        _loop_l = crane_raw(a10);
        n = m;
      }
    }
  }
}

std::string STQuicksort::list_to_string_helper(const List<uint64_t> &l) {
  // Explicit stack replaces the non-tail recursion of list_to_string_helper:
  // _call frames are pending calls, _after frames resume a caller.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_list_to_string_helper_in_Cons {
    uint64_t a0;
  };

  using _frame = std::variant<_call, _after_list_to_string_helper_in_Cons>;
  std::string _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto _f = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *_f.l;
      if (std::holds_alternative<typename List<uint64_t>::Nil>(l.v())) {
        _result = "";
      } else {
        const auto &[a0, a1] = std::get<typename List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_list_to_string_helper_in_Cons{a0});
        _stack.emplace_back(_call{crane_raw(a1)});
      }
    } else {
      auto _f =
          std::move(std::get<_after_list_to_string_helper_in_Cons>(_popped));
      _stack.pop_back();
      uint64_t a0 = _f.a0;
      _result =
          (std::to_string(a0) +
           (std::string(", ") + std::move(_result)).substr(0, 16777211))
              .substr(0, 16777211);
    }
  }
  return _result;
}

std::string STQuicksort::list_to_string(const List<uint64_t> &l) {
  return (std::string("[ ") +
          (list_to_string_helper(l) + std::string(" ]")).substr(0,
                                                                16777211))
             .substr(0, 16777211);
}

std::string STQuicksort::test_quicksort_ST() {
  return list_to_string(quicksort_ST_mine(input_lst1));
}

std::string STQuicksort::test_quicksort_fun() {
  return list_to_string(quicksort_fun(input_lst1));
}
