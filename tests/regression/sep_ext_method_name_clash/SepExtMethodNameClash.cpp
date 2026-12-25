#include "SepExtMethodNameClash.h"
#include <atomic>

namespace SepExtMethodNameClash {
Tree::~Tree() {
  // Release the children this node alone owns in a loop, not recursively, so a
  // deep value cannot overflow the stack.
  if (std::holds_alternative<Leaf>(v_mut())) {
    return;
  }
  if (auto *_alt = std::get_if<Node>(&v_mut())) {
    if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
          (_alt->a2 && _alt->a2.use_count() == 1))) {
      return;
    }
  }
  crane::small_vector<std::shared_ptr<Tree>> _stack = {};
  auto _drain = [&](variant_t &_v) {
    if (auto *_alt = std::get_if<Node>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        _stack.push_back(std::move(_alt->a0));
      }
      if (_alt->a2 && _alt->a2.use_count() == 1) {
        _stack.push_back(std::move(_alt->a2));
      }
    }
  };
  _drain(v_mut());
  while (!_stack.empty()) {
    auto _cur = std::move(_stack.back());
    _stack.pop_back();
    if (_cur.use_count() == 1) {
      std::atomic_thread_fence(std::memory_order_acquire);
      _drain(_cur->v_mut());
    }
  }
}

uint64_t Tree::clone0() const {
  const Tree *_self = this;

  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const Tree *_self;
  };

  struct _after_first_clone0 {
    uint64_t n;
    const Tree *r;
  };

  struct _after_second_clone0 {
    uint64_t n;
    uint64_t clone0_result;
  };

  using _frame = std::variant<_call, _after_first_clone0, _after_second_clone0>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{_self});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [_self] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<Tree::Leaf>(_self->v())) {
        _result = 0;
      } else {
        const auto &[l, n, r] = std::get<Tree::Node>(_self->v());
        _stack.emplace_back(_after_first_clone0{n, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_clone0>(_popped)) {
      auto [n, r_ptr] = std::move(std::get<_after_first_clone0>(_popped));
      _stack.pop_back();
      const Tree &r = *r_ptr;
      _stack.emplace_back(_after_second_clone0{n, _result});
      _stack.emplace_back(_call{r_ptr});
    } else {
      auto [n, clone0_result] =
          std::move(std::get<_after_second_clone0>(_popped));
      _stack.pop_back();
      _result = clone0_result + n + _result;
    }
  }
  return _result;
}

uint64_t Tree::leaf0() const {
  if (std::holds_alternative<Tree::Leaf>(this->v())) {
    return 1;
  }
  return 0;
}

const uint64_t total = sample.clone0() + sample.leaf0() + Tree::leaf().leaf0();
} // namespace SepExtMethodNameClash
