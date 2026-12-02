#include "loopify_adopted_fix_name_shared.h"

std::optional<Nat>
LoopifyAdoptedFixNameShared::f(const LoopifyAdoptedFixNameShared::tree &t,
                               Nat i) {
  // Explicit stack for the non-tail recursion of f.
  struct _call {
    Nat i;
    const LoopifyAdoptedFixNameShared::tree *t;
  };

  struct _call_loop {
    Nat k;
    const List<LoopifyAdoptedFixNameShared::tree> *ts;
  };

  using _frame = std::variant<_call, _call_loop>;
  std::optional<Nat> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{std::move(i), &t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [i, t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyAdoptedFixNameShared::tree &t = *t_ptr;
      crane::fn<
          std::optional<Nat>(std::optional<Nat>,
                             List<LoopifyAdoptedFixNameShared::tree>,
                             Nat)> struct_bytes =
          [](std::optional<Nat> pad,
             const List<LoopifyAdoptedFixNameShared::tree> &x, const Nat &x0) {
            auto loop = [&](const List<LoopifyAdoptedFixNameShared::tree> &ts,
                            Nat k) -> std::optional<Nat> {
              // Tail recursion as a loop.
              Nat cur_k = std::move(k);
              const List<LoopifyAdoptedFixNameShared::tree> *cur_ts = &ts;
              while (true) {
                if (std::holds_alternative<
                        List<LoopifyAdoptedFixNameShared::tree>::Nil>(
                        cur_ts->v())) {
                  if (pad.has_value()) {
                    const Nat &p = *pad;
                    return std::make_optional<Nat>(p.add(std::move(cur_k)));
                  }
                  return std::optional<Nat>();
                } else {
                  const auto &[t_, ts_] =
                      std::get<List<LoopifyAdoptedFixNameShared::tree>::Cons>(
                          cur_ts->v());
                  if (cur_k.ltb(Nat::s(Nat::s(Nat::s(Nat::o()))))) {
                    return f(t_, std::move(cur_k));
                  }
                  cur_k = cur_k.sub(Nat::s(Nat::s(Nat::s(Nat::o()))));
                  cur_ts = ts_.get();
                }
              }
            };
            return loop(x, x0);
          };
      if (std::holds_alternative<LoopifyAdoptedFixNameShared::tree::Leaf>(t.v())) {
        const auto &[n] =
            std::get<LoopifyAdoptedFixNameShared::tree::Leaf>(t.v());
        _result = std::make_optional<Nat>(n.add(std::move(i)));
      } else if (
          std::holds_alternative<LoopifyAdoptedFixNameShared::tree::Node>(t.v())) {
        const auto &[ts] =
            std::get<LoopifyAdoptedFixNameShared::tree::Node>(t.v());
        _result = struct_bytes(std::make_optional<Nat>(Nat::s(Nat::o())), *ts,
                               std::move(i));
      } else {
        const auto &[ts] =
            std::get<LoopifyAdoptedFixNameShared::tree::Arr>(t.v());
        _stack.emplace_back(_call_loop{std::move(i), ts.get()});
      }
    } else {
      auto [k, ts_ptr] = std::move(std::get<_call_loop>(_popped));
      _stack.pop_back();
      const List<LoopifyAdoptedFixNameShared::tree> &ts = *ts_ptr;
      if (std::holds_alternative<List<LoopifyAdoptedFixNameShared::tree>::Nil>(
              ts.v())) {
        _result = std::optional<Nat>();
      } else {
        const auto &[t_, ts_] =
            std::get<List<LoopifyAdoptedFixNameShared::tree>::Cons>(ts.v());
        if (k.ltb(Nat::s(Nat::s(Nat::o())))) {
          _stack.emplace_back(_call{std::move(k), &t_});
        } else {
          _stack.emplace_back(
              _call_loop{k.sub(Nat::s(Nat::s(Nat::o()))), ts_.get()});
        }
      }
    }
  }
  return _result;
}
