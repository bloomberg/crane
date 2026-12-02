#include "mutual_loopify_acc.h"

uint64_t MutualLoopifyAcc::tsum(uint64_t acc, const MutualLoopifyAcc::tree &t) {
  // Explicit stack for the non-tail recursion of tsum.
  struct _call {
    const MutualLoopifyAcc::tree *t;
  };

  struct _after_tsum {
    std::shared_ptr<MutualLoopifyAcc::forest> r;
  };

  using _frame = std::variant<_call, _after_tsum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MutualLoopifyAcc::tree &t = *t_ptr;
      if (std::holds_alternative<MutualLoopifyAcc::tree::Leaf>(t.v())) {
        const auto &[n] = std::get<MutualLoopifyAcc::tree::Leaf>(t.v());
        _result = acc + n;
      } else {
        const auto &[f] = std::get<MutualLoopifyAcc::tree::Node>(t.v());
        auto &&_sv0 = *f;
        if (std::holds_alternative<MutualLoopifyAcc::forest::Fnil>(_sv0.v())) {
          _result = acc;
        } else {
          const auto &[t0, r] =
              std::get<MutualLoopifyAcc::forest::Fcons>(_sv0.v());
          _stack.emplace_back(_after_tsum{r});
          _stack.emplace_back(_call{t0.get()});
        }
      }
    } else {
      auto [r] = std::move(std::get<_after_tsum>(_popped));
      _stack.pop_back();
      _result = fsum(_result, *r);
    }
  }
  return _result;
}

uint64_t MutualLoopifyAcc::fsum(uint64_t acc,
                                const MutualLoopifyAcc::forest &f) {
  // Explicit stack for the non-tail recursion of fsum.
  struct _call {
    const MutualLoopifyAcc::forest *f;
    uint64_t acc;
  };

  struct _call_tsum_entry {
    const MutualLoopifyAcc::tree *t;
    uint64_t acc0;
  };

  struct _after_first_tsum_entry {
    const MutualLoopifyAcc::forest *r;
  };

  using _frame = std::variant<_call, _call_tsum_entry, _after_first_tsum_entry>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&f, acc});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [f_ptr, acc] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MutualLoopifyAcc::forest &f = *f_ptr;
      if (std::holds_alternative<MutualLoopifyAcc::forest::Fnil>(f.v())) {
        _result = acc;
      } else {
        const auto &[t, r] = std::get<MutualLoopifyAcc::forest::Fcons>(f.v());
        _stack.emplace_back(_after_first_tsum_entry{r.get()});
        _stack.emplace_back(_call_tsum_entry{t.get(), acc});
      }
    } else if (std::holds_alternative<_call_tsum_entry>(_popped)) {
      auto [t_ptr, acc0] = std::move(std::get<_call_tsum_entry>(_popped));
      _stack.pop_back();
      const MutualLoopifyAcc::tree &t = *t_ptr;
      if (std::holds_alternative<MutualLoopifyAcc::tree::Leaf>(t.v())) {
        const auto &[n] = std::get<MutualLoopifyAcc::tree::Leaf>(t.v());
        _result = acc0 + n;
      } else {
        const auto &[f0] = std::get<MutualLoopifyAcc::tree::Node>(t.v());
        _stack.emplace_back(_call{f0.get(), acc0});
      }
    } else {
      auto [r_ptr] = std::move(std::get<_after_first_tsum_entry>(_popped));
      _stack.pop_back();
      const MutualLoopifyAcc::forest &r = *r_ptr;
      _stack.emplace_back(_call{&r, _result});
    }
  }
  return _result;
}

MutualLoopifyAcc::tree MutualLoopifyAcc::chain(uint64_t n,
                                               MutualLoopifyAcc::tree acc) {
  // Tail recursion as a loop.
  MutualLoopifyAcc::tree cur_acc = std::move(acc);
  while (n != 0) {
    cur_acc = tree::node(
        forest::fcons(std::move(cur_acc),
                      forest::fcons(tree::leaf(UINT64_C(1)), forest::fnil())));
    --n;
  }
  return cur_acc;
}

uint64_t MutualLoopifyAcc::go(uint64_t n) {
  return tsum(0, chain(n, tree::leaf(UINT64_C(0))));
}
