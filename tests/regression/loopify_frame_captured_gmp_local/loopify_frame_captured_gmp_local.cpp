#include "loopify_frame_captured_gmp_local.h"

mpz_class LoopifyFrameCapturedGmpLocal::g(const mpz_class &c,
                                          const mpz_class &a) {
  const mpz_class &acc = a;

  // _stack holds the calls still to run and the work left after each.
  struct _call {
    mpz_class acc;
    mpz_class k;
  };

  struct _after_h {
    mpz_class acc;
  };

  using _frame = std::variant<_call, _after_h>;
  mpz_class _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{acc, c});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [acc, c] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (c <= 0) {
        _result = (6_mpz);
      } else {
        mpz_class k1 = c - 1;
        auto h31 = [](const mpz_class &j) -> mpz_class {
          mpz_class cur_j = j;
          while (cur_j > 0) {
            mpz_class j1 = cur_j - 1;
            cur_j = std::move(j1);
          }
          return (7_mpz);
        };
        h31((1_mpz));
        auto h37 = [&](const mpz_class &m, const mpz_class &d) -> mpz_class {
          // _stack holds the calls still to run and the work left after each.
          struct _call {
            mpz_class d;
            mpz_class m;
          };

          struct _after_h37 {};

          using _frame = std::variant<_call, _after_h37>;
          mpz_class _result{};
          crane::small_vector<_frame> _stack;
          _stack.emplace_back(_call{d, m});
          while (!_stack.empty()) {
            _frame &_popped = _stack.back();
            if (std::holds_alternative<_call>(_popped)) {
              auto [d, m] = std::move(std::get<_call>(_popped));
              _stack.pop_back();
              if (m <= 0) {
                _result = ((1_mpz) >= d ? (1_mpz) - d : mpz_class(0));
              } else {
                mpz_class m1 = m - 1;
                _stack.emplace_back(_after_h37{});
                _stack.emplace_back(_call{acc, std::move(m1)});
              }
            } else {
              _stack.pop_back();
              mpz_class w = std::move(_result);
              _result = (w + w);
            }
          }
          return _result;
        };
        h37((2_mpz), acc);
        _stack.emplace_back(_after_h{acc});
        _stack.emplace_back(_call{a, std::move(k1)});
      }
    } else {
      auto [acc] = std::move(std::get<_after_h>(_popped));
      _stack.pop_back();
      mpz_class w = std::move(_result);
      _result = (w + acc);
    }
  }
  return _result;
}
