#include "loopification_quicksort_bug.h"

List<uint64_t> QuicksortFun::quicksort_fun(const List<uint64_t> &x) {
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

std::string QuicksortFun::list_to_string_helper(const List<uint64_t> &l) {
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

std::string QuicksortFun::list_to_string(const List<uint64_t> &l) {
  return (std::string("[ ") +
          (list_to_string_helper(l) + std::string(" ]")).substr(0,
                                                                16777211))
             .substr(0, 16777211);
}

std::string QuicksortFun::test_quicksort_fun() {
  return list_to_string(quicksort_fun(input_lst1));
}
