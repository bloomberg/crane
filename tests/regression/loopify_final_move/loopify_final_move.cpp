#include "loopify_final_move.h"

std::pair<final_move_support::buffer, uint64_t>
LoopifyFinalMove::thread_end(final_move_support::buffer b, uint64_t k) {
  // Explicit stack for the non-tail recursion of thread_end.
  struct _call {
    uint64_t k;
  };

  struct _after_thread_end {
    uint64_t k;
  };

  using _frame = std::variant<_call, _after_thread_end>;
  std::pair<final_move_support::buffer, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{k});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [k] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (k == 0) {
        _result = std::make_pair(
            final_move_support::push(std::move(b), UINT64_C(7)), UINT64_C(0));
      } else {
        uint64_t k_ = k - 1;
        _stack.emplace_back(_after_thread_end{k});
        _stack.emplace_back(_call{k_});
      }
    } else {
      auto [k] = std::move(std::get<_after_thread_end>(_popped));
      _stack.pop_back();
      auto [b_, n] = std::move(_result);
      _result = std::make_pair(std::move(b_), k + n);
    }
  }
  return _result;
}

std::pair<final_move_support::buffer, uint64_t>
LoopifyFinalMove::thread_both(final_move_support::buffer b, uint64_t k) {
  // Explicit stack for the non-tail recursion of thread_both.
  struct _call {
    uint64_t k;
  };

  struct _after_thread_both {
    uint64_t k;
  };

  using _frame = std::variant<_call, _after_thread_both>;
  std::pair<final_move_support::buffer, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{k});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [k] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (k == 0) {
        _result = std::make_pair(final_move_support::push(b, UINT64_C(7)),
                                 UINT64_C(0));
      } else {
        uint64_t k_ = k - 1;
        _stack.emplace_back(_after_thread_both{k});
        _stack.emplace_back(_call{k_});
      }
    } else {
      auto [k] = std::move(std::get<_after_thread_both>(_popped));
      _stack.pop_back();
      auto [b_, n] = std::move(_result);
      _result = std::make_pair(
          std::move(b_), k + n + (static_cast<std::uint64_t>(b.items.size())));
    }
  }
  return _result;
}

List<final_move_support::buffer>
LoopifyFinalMove::thread_tree(final_move_support::buffer b, const Tree &t) {
  // Explicit stack for the non-tail recursion of thread_tree.
  struct _call {
    const Tree *t;
  };

  struct _after_first_thread_tree {
    const Tree *r;
  };

  struct _after_second_thread_tree {
    List<final_move_support::buffer> thread_tree_result;
  };

  using _frame =
      std::variant<_call, _after_first_thread_tree, _after_second_thread_tree>;
  List<final_move_support::buffer> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const Tree &t = *t_ptr;
      if (std::holds_alternative<Tree::Leaf>(t.v())) {
        const auto &[x] = std::get<Tree::Leaf>(t.v());
        _result = List<final_move_support::buffer>::cons(
            final_move_support::push(b, x),
            List<final_move_support::buffer>::nil());
      } else {
        const auto &[l, r] = std::get<Tree::Node>(t.v());
        _stack.emplace_back(_after_first_thread_tree{r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_thread_tree>(_popped)) {
      auto [r_ptr] = std::move(std::get<_after_first_thread_tree>(_popped));
      _stack.pop_back();
      const Tree &r = *r_ptr;
      _stack.emplace_back(_after_second_thread_tree{std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      auto [thread_tree_result] =
          std::move(std::get<_after_second_thread_tree>(_popped));
      _stack.pop_back();
      _result = thread_tree_result.app(std::move(_result));
    }
  }
  return _result;
}
