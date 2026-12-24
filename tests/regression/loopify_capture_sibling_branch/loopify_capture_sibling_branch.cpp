#include "loopify_capture_sibling_branch.h"

bool LoopifyCaptureSiblingBranch::adopted(
    bool w, const LoopifyCaptureSiblingBranch::T::q &x) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyCaptureSiblingBranch::T::q *x;
    bool w;
  };

  struct _call_go {
    const List<LoopifyCaptureSiblingBranch::T::q> *xs;
    bool env;
    bool r;
  };

  struct _after_first_go {
    const LoopifyCaptureSiblingBranch::T::q *b;
  };

  struct _after_first_adopted {
    bool r;
    const List<LoopifyCaptureSiblingBranch::T::q> *tl;
  };

  using _frame =
      std::variant<_call, _call_go, _after_first_go, _after_first_adopted>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&x, w});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyCaptureSiblingBranch::T::q &x = *std::get<_call>(_popped).x;
      auto [_, w] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<LoopifyCaptureSiblingBranch::T::q::Tail>(x.v())) {
        const auto &[r] =
            std::get<LoopifyCaptureSiblingBranch::T::q::Tail>(x.v());
        if (std::holds_alternative<LoopifyCaptureSiblingBranch::T::lim::Lim0>(
                r.v())) {
          _result = false;
        } else {
          _result = w;
        }
      } else {
        const auto &[r, ws, b] =
            std::get<LoopifyCaptureSiblingBranch::T::q::With>(x.v());
        _stack.emplace_back(_after_first_go{b.get()});
        _stack.emplace_back(_call_go{ws.get(), w, r});
      }
    } else if (std::holds_alternative<_call_go>(_popped)) {
      const List<LoopifyCaptureSiblingBranch::T::q> &xs =
          *std::get<_call_go>(_popped).xs;
      auto [_, env, r] = std::move(std::get<_call_go>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyCaptureSiblingBranch::T::q>::Nil>(
              xs.v())) {
        _result = env;
      } else {
        const auto &[y, tl] =
            std::get<List<LoopifyCaptureSiblingBranch::T::q>::Cons>(xs.v());
        bool _tmp1;
        if (r) {
          _tmp1 = false;
          _stack.emplace_back(_call_go{tl.get(), _tmp1, r});
        } else {
          _stack.emplace_back(_after_first_adopted{r, tl.get()});
          _stack.emplace_back(_call{&y, env});
        }
      }
    } else if (std::holds_alternative<_after_first_go>(_popped)) {
      const LoopifyCaptureSiblingBranch::T::q &b =
          *std::get<_after_first_go>(_popped).b;
      _stack.pop_back();
      auto w1 = _result;
      _stack.emplace_back(_call{&b, w1});
    } else {
      const List<LoopifyCaptureSiblingBranch::T::q> &tl =
          *std::get<_after_first_adopted>(_popped).tl;
      auto [r, _] = std::move(std::get<_after_first_adopted>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call_go{&tl, _result, r});
    }
  }
  return _result;
}

uint64_t LoopifyCaptureSiblingBranch::separate(
    const LoopifyCaptureSiblingBranch::T::src &s) {
  if (std::holds_alternative<LoopifyCaptureSiblingBranch::T::src::Deep>(s.v())) {
    const auto &[r, l] =
        std::get<LoopifyCaptureSiblingBranch::T::src::Deep>(s.v());

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<uint64_t> *xs;
    };

    struct _after_go {
      uint64_t y;
    };

    using _frame = std::variant<_call, _after_go>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const List<uint64_t> &l = *std::get<_call>(_popped).xs;
        _stack.pop_back();
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          _result = r;
        } else {
          const auto &[y, tl] = std::get<List<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_go{y});
          _stack.emplace_back(_call{tl.get()});
        }
      } else {
        auto [y] = std::move(std::get<_after_go>(_popped));
        _stack.pop_back();
        _result = y + (_result + r);
      }
    }
    return _result;
  } else {
    const auto &[r] =
        std::get<LoopifyCaptureSiblingBranch::T::src::Flat>(s.v());
    if (std::holds_alternative<LoopifyCaptureSiblingBranch::T::lim::NoLim>(
            r.v())) {
      return 0;
    } else {
      const auto &[n] =
          std::get<LoopifyCaptureSiblingBranch::T::lim::Lim0>(r.v());
      return n;
    }
  }
}

uint64_t LoopifyCaptureSiblingBranch::shadowed(
    const LoopifyCaptureSiblingBranch::T::lim &r,
    const LoopifyCaptureSiblingBranch::T::q &x) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyCaptureSiblingBranch::T::q *x;
    LoopifyCaptureSiblingBranch::T::lim r;
  };

  struct _call_go {
    const List<LoopifyCaptureSiblingBranch::T::q> *xs;
    bool r1;
    bool r0;
  };

  struct _after_first_go {
    const LoopifyCaptureSiblingBranch::T::q *b;
    LoopifyCaptureSiblingBranch::T::lim r;
  };

  struct _after_second_shadowed {
    uint64_t go_result;
  };

  struct _after_first_shadowed {
    bool r0;
    bool r1;
    const List<LoopifyCaptureSiblingBranch::T::q> *tl;
  };

  struct _after_second_go {
    uint64_t shadowed_result;
  };

  using _frame =
      std::variant<_call, _call_go, _after_first_go, _after_second_shadowed,
                   _after_first_shadowed, _after_second_go>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&x, r});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyCaptureSiblingBranch::T::q &x = *std::get<_call>(_popped).x;
      auto [_, r] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<LoopifyCaptureSiblingBranch::T::q::Tail>(x.v())) {
        const auto &[k] =
            std::get<LoopifyCaptureSiblingBranch::T::q::Tail>(x.v());
        if (std::holds_alternative<LoopifyCaptureSiblingBranch::T::lim::NoLim>(
                r.v())) {
          if (std::holds_alternative<LoopifyCaptureSiblingBranch::T::lim::NoLim>(
                  k.v())) {
            _result = 7;
          } else {
            const auto &[n] =
                std::get<LoopifyCaptureSiblingBranch::T::lim::Lim0>(k.v());
            _result = n;
          }
        } else {
          const auto &[n] =
              std::get<LoopifyCaptureSiblingBranch::T::lim::Lim0>(r.v());
          if (std::holds_alternative<LoopifyCaptureSiblingBranch::T::lim::NoLim>(
                  k.v())) {
            _result = std::move(n);
          } else {
            const auto &[n0] =
                std::get<LoopifyCaptureSiblingBranch::T::lim::Lim0>(k.v());
            _result = n0;
          }
        }
      } else {
        const auto &[r0, ws, b] =
            std::get<LoopifyCaptureSiblingBranch::T::q::With>(x.v());
        _stack.emplace_back(_after_first_go{b.get(), std::move(r)});
        _stack.emplace_back(_call_go{ws.get(), r0, r0});
      }
    } else if (std::holds_alternative<_call_go>(_popped)) {
      const List<LoopifyCaptureSiblingBranch::T::q> &xs =
          *std::get<_call_go>(_popped).xs;
      auto [_, r1, r0] = std::move(std::get<_call_go>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyCaptureSiblingBranch::T::q>::Nil>(
              xs.v())) {
        if (r1) {
          _result = 1;
        } else {
          _result = 2;
        }
      } else {
        const auto &[y, tl] =
            std::get<List<LoopifyCaptureSiblingBranch::T::q>::Cons>(xs.v());
        _stack.emplace_back(_after_first_shadowed{r0, r1, tl.get()});
        _stack.emplace_back(_call{&y, T::lim::lim0(5)});
      }
    } else if (std::holds_alternative<_after_first_go>(_popped)) {
      const LoopifyCaptureSiblingBranch::T::q &b =
          *std::get<_after_first_go>(_popped).b;
      auto [_, r] = std::move(std::get<_after_first_go>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_shadowed{_result});
      _stack.emplace_back(_call{&b, std::move(r)});
    } else if (std::holds_alternative<_after_second_shadowed>(_popped)) {
      auto [go_result] = std::move(std::get<_after_second_shadowed>(_popped));
      _stack.pop_back();
      _result = go_result + _result;
    } else if (std::holds_alternative<_after_first_shadowed>(_popped)) {
      const List<LoopifyCaptureSiblingBranch::T::q> &tl =
          *std::get<_after_first_shadowed>(_popped).tl;
      auto [r0, r1, _] = std::move(std::get<_after_first_shadowed>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_go{_result});
      _stack.emplace_back(_call_go{&tl, r1 ? false : r0, r0});
    } else {
      auto [shadowed_result] = std::move(std::get<_after_second_go>(_popped));
      _stack.pop_back();
      _result = shadowed_result + _result;
    }
  }
  return _result;
}
