#include "loopify_shared_variant_moved_read.h"

LoopifySharedVariantMovedRead::tree
LoopifySharedVariantMovedRead::g(const List<uint64_t> &l) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto k =
      crane::immortal(tree::node(tree::leaf(), 1, tree::leaf()));
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = crane::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[_, r] = *c;
    if (crane::holds_alternative<List<uint64_t>::Nil>(r->v())) {
      return k;
    }
    cur_l = r.get();
  }
  return tree::leaf();
}

uint64_t LoopifySharedVariantMovedRead::size(
    const LoopifySharedVariantMovedRead::tree &t) {
  // _stack holds the calls still to run and the work left after each.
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
      const LoopifySharedVariantMovedRead::tree &t =
          *crane::get<_call>(_popped).t;
      _stack.pop_back();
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
      const LoopifySharedVariantMovedRead::tree &b =
          *crane::get<_after_first_size>(_popped).b;
      _stack.pop_back();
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
