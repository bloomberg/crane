#include "st_quicksort.h"

uint64_t lomuto_scan(std::span<uint64_t> arr, uint64_t pv, uint64_t,
                     uint64_t hi, uint64_t i, uint64_t s) {
  // Tail recursion as a loop.
  while (i < hi) {
    uint64_t v = arr[i];
    if (v <= pv) {
      std::swap(arr[i], arr[s]);
      ++s;
    }
    ++i;
  }
  return s;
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
  // Explicit stack for the non-tail recursion of quicksort_fun.
  struct _call {
    List<uint64_t> x;
  };

  struct _after_first_quicksort_fun {
    uint64_t n;
    std::shared_ptr<List<uint64_t>> l;
  };

  struct _after_second_quicksort_fun {
    uint64_t n;
    List<uint64_t> quicksort_fun_result;
  };

  using _frame = std::variant<_call, _after_first_quicksort_fun,
                              _after_second_quicksort_fun>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{x});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [x] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(x.v_mut())) {
        _result = List<uint64_t>::nil();
      } else {
        auto &[n, l] = std::get<List<uint64_t>::Cons>(x.v_mut());
        const List<uint64_t> &l_value = *l;
        _stack.emplace_back(_after_first_quicksort_fun{n, l});
        _stack.emplace_back(
            _call{l_value.filter([=](uint64_t x0) { return x0 < n; })});
      }
    } else if (std::holds_alternative<_after_first_quicksort_fun>(_popped)) {
      auto [n, l] = std::move(std::get<_after_first_quicksort_fun>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l_value = *l;
      _stack.emplace_back(_after_second_quicksort_fun{n, std::move(_result)});
      _stack.emplace_back(
          _call{l_value.filter([=](uint64_t x0) { return n <= x0; })});
    } else {
      auto [n, quicksort_fun_result] =
          std::move(std::get<_after_second_quicksort_fun>(_popped));
      _stack.pop_back();
      _result = quicksort_fun_result.app(List<uint64_t>::cons(
          n, List<uint64_t>::nil())
                                             .app(std::move(_result)));
    }
  }
  return _result;
}

List<uint64_t> STQuicksort::quicksort_ST_mine(const List<uint64_t> &xs) {
  if (std::holds_alternative<List<uint64_t>::Nil>(xs.v())) {
    return List<uint64_t>::nil();
  } else {
    std::shared_ptr<std::vector<uint64_t>> arr =
        ST::array_of_list<uint64_t>(xs);
    quicksort_ST(*arr, 0, std::sub_sat<uint64_t>(xs.length(), UINT64_C(1)));
    return ST::array_to_list<uint64_t>(*arr);
  }
}

uint64_t STQuicksort::nth(uint64_t n, const List<uint64_t> &l,
                          uint64_t default_) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (n != 0) {
    uint64_t m = n - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return default_;
    } else {
      const auto &[_, l_] = std::get<List<uint64_t>::Cons>(cur_l->v());
      cur_l = l_.get();
      n = m;
    }
  }
  if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
    return default_;
  } else {
    const auto &[x, _] = std::get<List<uint64_t>::Cons>(cur_l->v());
    return x;
  }
}

std::string STQuicksort::list_to_string_helper(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of list_to_string_helper.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_list_to_string_helper {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_list_to_string_helper>;
  std::string _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = "";
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_list_to_string_helper{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_list_to_string_helper>(_popped));
      _stack.pop_back();
      _result =
          (std::to_string(x) +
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
