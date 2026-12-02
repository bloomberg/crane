#include "loopify_shared_variant_moved_read.h"

LoopifySharedVariantMovedRead::tree
LoopifySharedVariantMovedRead::g(const List<uint64_t> &l) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto k =
      crane::immortal(List<uint64_t>::cons(UINT64_C(1), List<uint64_t>::nil()));
  static const auto k_1 =
      crane::immortal(tree::node(tree::leaf(), UINT64_C(1), tree::leaf()));
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (crane::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      LoopifySharedVariantMovedRead::tree _result = tree::leaf();
      while (_pending != 0) {
        _result = k.template fold_left<LoopifySharedVariantMovedRead::tree>(
            [](LoopifySharedVariantMovedRead::tree acc, uint64_t) {
              return acc;
            },
            std::move(_result));
        --_pending;
      }
      return _result;
    } else {
      const auto &[_, r] = crane::get<List<uint64_t>::Cons>(cur_l->v());
      const List<uint64_t> &r_value = *r;
      if (crane::holds_alternative<List<uint64_t>::Nil>(r_value.v())) {
        LoopifySharedVariantMovedRead::tree _result =
            k.template fold_left<LoopifySharedVariantMovedRead::tree>(
                [](LoopifySharedVariantMovedRead::tree acc, uint64_t) {
                  return acc;
                },
                k_1);
        while (_pending != 0) {
          _result = k.template fold_left<LoopifySharedVariantMovedRead::tree>(
              [](LoopifySharedVariantMovedRead::tree acc, uint64_t) {
                return acc;
              },
              std::move(_result));
          --_pending;
        }
        return _result;
      } else {
        ++_pending;
        cur_l = &r_value;
      }
    }
  }
}

uint64_t LoopifySharedVariantMovedRead::size(
    const LoopifySharedVariantMovedRead::tree &t) {
  // Explicit stack for the non-tail recursion of size.
  struct _call {
    const LoopifySharedVariantMovedRead::tree *t;
  };

  struct _after_first_size {
    const LoopifySharedVariantMovedRead::tree *b;
  };

  struct _after_second_size {
    uint64_t size_a;
  };

  using _frame = std::variant<_call, _after_first_size, _after_second_size>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (crane::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(crane::get<_call>(_popped));
      _stack.pop_back();
      const LoopifySharedVariantMovedRead::tree &t = *t_ptr;
      if (crane::holds_alternative<LoopifySharedVariantMovedRead::tree::Leaf>(
              t.v())) {
        _result = 0;
      } else {
        const auto &[a, _, b] =
            crane::get<LoopifySharedVariantMovedRead::tree::Node>(t.v());
        _stack.emplace_back(_after_first_size{b.get()});
        _stack.emplace_back(_call{a.get()});
      }
    } else if (crane::holds_alternative<_after_first_size>(_popped)) {
      auto [b_ptr] = std::move(crane::get<_after_first_size>(_popped));
      _stack.pop_back();
      const LoopifySharedVariantMovedRead::tree &b = *b_ptr;
      _stack.emplace_back(_after_second_size{_result});
      _stack.emplace_back(_call{&b});
    } else {
      auto [size_a] = std::move(crane::get<_after_second_size>(_popped));
      _stack.pop_back();
      _result = size_a + _result + 1;
    }
  }
  return _result;
}
