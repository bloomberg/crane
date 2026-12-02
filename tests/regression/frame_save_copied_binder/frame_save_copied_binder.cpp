#include "frame_save_copied_binder.h"

bool FrameSaveCopiedBinder::accepting(const crane::list<uint64_t> &st) {
  if (st.empty()) {
    return false;
  }
  const uint64_t &x = st.front();
  return Nat::even(x);
}

crane::list<uint64_t>
FrameSaveCopiedBinder::step(uint64_t a, const crane::list<uint64_t> &st) {
  return crane::cons(a, st);
}

std::optional<std::optional<std::pair<
    std::pair<crane::list<uint64_t>, crane::list<uint64_t>>, uint64_t>>>
FrameSaveCopiedBinder::lookup(std::optional<uint64_t> m, uint64_t a) {
  if (m.has_value()) {
    const uint64_t &k = *m;
    if (k == a) {
      return std::make_optional<std::optional<std::pair<
          std::pair<crane::list<uint64_t>, crane::list<uint64_t>>, uint64_t>>>(
          std::optional<
              std::pair<std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                        uint64_t>>());
    }
    return std::optional<std::optional<std::pair<
        std::pair<crane::list<uint64_t>, crane::list<uint64_t>>, uint64_t>>>();
  }
  return std::optional<std::optional<std::pair<
      std::pair<crane::list<uint64_t>, crane::list<uint64_t>>, uint64_t>>>();
}

std::pair<uint64_t, std::optional<std::pair<
                        std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                        uint64_t>>>
FrameSaveCopiedBinder::scan(std::optional<uint64_t> m,
                            const crane::list<uint64_t> &s, uint64_t i,
                            const crane::list<uint64_t> &st) {
  // Explicit stack for the non-tail recursion of scan.
  struct _call {
    crane::list<uint64_t> st;
    uint64_t i;
    crane::list<uint64_t> s;
  };

  struct _after_scan {
    uint64_t i;
    uint64_t a;
    crane::list<uint64_t> s_;
    crane::list<uint64_t> st_;
    crane::list<uint64_t> s;
    crane::list<uint64_t> st;
  };

  using _frame = std::variant<_call, _after_scan>;
  std::pair<
      uint64_t,
      std::optional<std::pair<
          std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
          uint64_t>>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{st, i, s});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [st, i, s] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (s.empty()) {
        if (accepting(st)) {
          _result = std::make_pair(
              UINT64_C(0),
              std::make_optional<std::pair<
                  std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                  uint64_t>>(
                  std::make_pair(std::make_pair(crane::list<uint64_t>{},
                                                crane::list<uint64_t>{}),
                                 i)));
        } else {
          _result = std::make_pair(
              UINT64_C(1),
              std::optional<std::pair<
                  std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                  uint64_t>>());
        }
      } else {
        const uint64_t &a = s.front();
        crane::list<uint64_t> s_ = s.tail();
        crane::list<uint64_t> st_ = step(a, st);
        std::pair<uint64_t,
                  std::optional<std::pair<
                      std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                      uint64_t>>> mp;
        auto _cs = lookup(m, a);
        if (_cs.has_value()) {
          const std::optional<
              std::pair<std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                        uint64_t>> &o = *_cs;
          mp = std::make_pair(UINT64_C(2), o);
          {
            auto [c, o] = std::move(mp);
            if (o.has_value()) {
              const std::pair<
                  std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                  uint64_t> &p0 = *o;
              const auto &[p1, qi] = p0;
              const auto &[p, q] = p1;
              _result = std::make_pair(
                  c,
                  std::make_optional<std::pair<
                      std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                      uint64_t>>(
                      std::make_pair(std::make_pair(crane::cons(a, p), q),
                                     qi)));
            } else if (accepting(st_)) {
              _result = std::make_pair(
                  c,
                  std::make_optional<std::pair<
                      std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                      uint64_t>>(std::make_pair(
                      std::make_pair(crane::cons(a, crane::list<uint64_t>{}),
                                     std::move(s_)),
                      std::sub_sat<uint64_t>(i, UINT64_C(1)))));
            } else if (accepting(st)) {
              _result = std::make_pair(
                  c,
                  std::make_optional<std::pair<
                      std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                      uint64_t>>(std::make_pair(
                      std::make_pair(crane::list<uint64_t>{}, std::move(s)),
                      i)));
            } else {
              _result = std::make_pair(
                  c + 1,
                  std::optional<std::pair<
                      std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                      uint64_t>>());
            }
          }
        } else {
          _stack.emplace_back(
              _after_scan{i, a, s_, st_, std::move(s), std::move(st)});
          _stack.emplace_back(
              _call{std::move(st_), std::sub_sat<uint64_t>(i, UINT64_C(1)),
                    std::move(s_)});
        }
      }
    } else {
      auto [i, a, s_, st_, s, st] = std::move(std::get<_after_scan>(_popped));
      _stack.pop_back();
      auto mp = std::move(_result);
      auto [c, o] = std::move(mp);
      if (o.has_value()) {
        const std::pair<std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                        uint64_t> &p0 = *o;
        const auto &[p1, qi] = p0;
        const auto &[p, q] = p1;
        _result = std::make_pair(
            c, std::make_optional<std::pair<
                   std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                   uint64_t>>(
                   std::make_pair(std::make_pair(crane::cons(a, p), q), qi)));
      } else if (accepting(st_)) {
        _result = std::make_pair(
            c, std::make_optional<std::pair<
                   std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                   uint64_t>>(std::make_pair(
                   std::make_pair(crane::cons(a, crane::list<uint64_t>{}),
                                  std::move(s_)),
                   std::sub_sat<uint64_t>(i, UINT64_C(1)))));
      } else if (accepting(st)) {
        _result = std::make_pair(
            c, std::make_optional<std::pair<
                   std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                   uint64_t>>(std::make_pair(
                   std::make_pair(crane::list<uint64_t>{}, std::move(s)), i)));
      } else {
        _result = std::make_pair(
            c + 1, std::optional<std::pair<
                       std::pair<crane::list<uint64_t>, crane::list<uint64_t>>,
                       uint64_t>>());
      }
    }
  }
  return _result;
}

bool Nat::even(uint64_t n) {
  // Tail recursion as a loop.
  while (n != 0) {
    uint64_t n0 = n - 1;
    if (n0 == 0) {
      return false;
    }
    uint64_t n_ = n0 - 1;
    n = n_;
  }
  return true;
}
