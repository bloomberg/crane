#include "global_state.h"

std::pair<uint64_t, uint64_t> GlobalStateTests::new_and_read_both_nat() {
  return GlobalStateExamples::new_and_read_both_nat();
}

uint64_t GlobalStateTests::fib_Glob(uint64_t n) {
  if (n < 2) {
    return n;
  }
  uint64_t x = 0;
  uint64_t y = 1;
  // Tail recursion as a loop.
  while (n != 0) {
    uint64_t x_ = x;
    x = y;
    y = x_ + y;
    --n;
  }
  return x;
}

uint64_t GlobalStateTests::fib_fun(uint64_t n) {
  // Explicit stack for the non-tail recursion of fib_fun.
  struct _call {
    uint64_t n;
  };

  struct _after_first_fib_fun {
    uint64_t m;
  };

  struct _after_second_fib_fun {
    uint64_t fib_fun_m0;
  };

  using _frame =
      std::variant<_call, _after_first_fib_fun, _after_second_fib_fun>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = 0;
      } else {
        uint64_t m0 = n - 1;
        if (m0 == 0) {
          _result = 1;
        } else {
          uint64_t m = m0 - 1;
          _stack.emplace_back(_after_first_fib_fun{m});
          _stack.emplace_back(_call{m0});
        }
      }
    } else if (std::holds_alternative<_after_first_fib_fun>(_popped)) {
      auto [m] = std::move(std::get<_after_first_fib_fun>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_fib_fun{_result});
      _stack.emplace_back(_call{m});
    } else {
      auto [fib_fun_m0] = std::move(std::get<_after_second_fib_fun>(_popped));
      _stack.pop_back();
      _result = fib_fun_m0 + _result;
    }
  }
  return _result;
}

std::shared_ptr<uint64_t> GlobalStateTests::counter() {
  return GlobalStateExamples::start_counter();
}

uint64_t GlobalStateTests::counter_next_mine(uint64_t *ctr) {
  return GlobalStateExamples::counter_next(ctr);
}

std::string GlobalStateTests::gensym(uint64_t *counter0,
                                     const std::string &prefix) {
  uint64_t v = counter_next_mine(counter0);
  return (prefix + std::to_string(v)).substr(0, 16777211);
}

List<std::string> GlobalStateTests::gensyms_io(std::string prefix, uint64_t n) {
  return GlobalStateExamples::gensyms_io(std::move(prefix), n);
}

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

std::pair<uint64_t, uint64_t> GlobalStateExamples::new_and_read_both_nat() {
  uint64_t r1 = 5;
  uint64_t r2 = 6;
  return std::make_pair(r1, r2);
}

std::shared_ptr<uint64_t> GlobalStateExamples::start_counter() {
  return std::make_shared<uint64_t>(UINT64_C(0));
}

uint64_t GlobalStateExamples::counter_next(uint64_t *ctr) {
  uint64_t a = *ctr;
  *ctr = a + 1;
  return a;
}

std::string GlobalStateExamples::gensym_io(uint64_t *ctr,
                                           const std::string &prefix) {
  uint64_t v = counter_next(ctr);
  std::string s = (prefix + std::to_string(v)).substr(0, 16777211);
  std::cout << s << '\n';
  return s;
}

List<std::string> GlobalStateExamples::gensyms_io(std::string prefix,
                                                  uint64_t n) {
  std::shared_ptr<uint64_t> ctr = start_counter();
  List<std::string> names = ST::for_each_with<uint64_t, List<std::string>>(
      ListDef::seq(0, n), List<std::string>::nil(),
      [=, ctr = std::move(ctr), prefix = std::move(prefix)](
          const List<std::string> &acc,
          uint64_t) {
        return List<std::string>::cons(gensym_io(&*ctr, prefix), acc);
      });
  return names.rev();
}
