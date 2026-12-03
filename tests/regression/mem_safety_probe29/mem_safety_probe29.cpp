#include "mem_safety_probe29.h"

MemSafetyProbe29::outer
MemSafetyProbe29::dup_inner(const MemSafetyProbe29::inner &i) {
  return outer::onode(outer::onode(outer::oleaf(), i, outer::oleaf()), i,
                      outer::onode(outer::oleaf(), i, outer::oleaf()));
}

MemSafetyProbe29::tree3 MemSafetyProbe29::build_tree3(uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_first_build_tree3 {
    uint64_t n;
    uint64_t n_;
  };

  struct _after_second_build_tree3 {
    uint64_t n;
    uint64_t n_;
    MemSafetyProbe29::tree3 build_tree3_n_;
  };

  struct _after_third_build_tree3 {
    uint64_t n;
    MemSafetyProbe29::tree3 build_tree3_n__0;
    MemSafetyProbe29::tree3 build_tree3_n__1;
  };

  using _frame =
      std::variant<_call, _after_first_build_tree3, _after_second_build_tree3,
                   _after_third_build_tree3>;
  MemSafetyProbe29::tree3 _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = tree3::t3leaf();
      } else {
        uint64_t n_ = n - 1;
        _stack.emplace_back(_after_first_build_tree3{n, n_});
        _stack.emplace_back(_call{n_});
      }
    } else if (std::holds_alternative<_after_first_build_tree3>(_popped)) {
      auto [n, n_] = std::move(std::get<_after_first_build_tree3>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_build_tree3{n, n_, std::move(_result)});
      _stack.emplace_back(_call{n_});
    } else if (std::holds_alternative<_after_second_build_tree3>(_popped)) {
      auto [n, n_, build_tree3_n_] =
          std::move(std::get<_after_second_build_tree3>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_third_build_tree3{n, std::move(build_tree3_n_),
                                                   std::move(_result)});
      _stack.emplace_back(_call{n_});
    } else {
      auto [n, build_tree3_n__0, build_tree3_n__1] =
          std::move(std::get<_after_third_build_tree3>(_popped));
      _stack.pop_back();
      _result =
          tree3::t3node(std::move(build_tree3_n__0),
                        std::move(build_tree3_n__1), std::move(_result), n);
    }
  }
  return _result;
}
