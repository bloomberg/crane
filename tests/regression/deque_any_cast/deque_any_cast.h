#pragma once
/// @file
/// WIP test: demonstrate bad_any_cast when DequeList mapping is used.
///
/// The bug: Crane generates any_cast\<Datatypes::List\<T\>\> in code that
/// handles erased list types, but the runtime value is actually std::deque\<T\>
/// due to the DequeList mapping. The any_cast fails because the stored type
/// doesn't match.
///
/// Pattern: A dependent record (Monoid) erases its carrier type. mfold takes
/// list (m_carrier M), which becomes List\<std::any\> in any_cast. But with
/// DequeList, the runtime value is std::deque\<std::any\>.

#include "obj.h"
#include "small_vector.h"
#include <concepts>
#include <cstdint>
#include <deque>
#include <utility>
#include <variant>

template <typename I>
concept Monoid = requires {
  typename I::m_carrier;
  {
    I::m_op(std::declval<typename I::m_carrier>(),
            std::declval<typename I::m_carrier>())
  } -> std::convertible_to<typename I::m_carrier>;
} && (requires {
  {
    I::m_id()
  }
  -> std::convertible_to<typename I::m_carrier>;
} || requires {
  {
    I::m_id
  }
  -> std::convertible_to<typename I::m_carrier>;
});

struct DequeAnyCast {
  using m_carrier = crane::obj;

  struct nat_monoid {
    using m_carrier = uint64_t;

    static constexpr uint64_t m_op(uint64_t n, uint64_t m) { return n + m; }

    static constexpr uint64_t m_id() { return 0; }
  };

  static_assert(Monoid<nat_monoid>);

  template <Monoid MonoidI>
  static typename MonoidI::m_carrier
  mfold(const std::deque<typename MonoidI::m_carrier> &l) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      std::deque<typename MonoidI::m_carrier> l;
    };

    struct _after_mfold {
      typename MonoidI::m_carrier x;
    };

    using _frame = std::variant<_call, _after_mfold>;
    typename MonoidI::m_carrier _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (l.empty()) {
          _result = MonoidI::m_id();
        } else {
          const typename MonoidI::m_carrier &x = l.front();
          std::deque<typename MonoidI::m_carrier> rest =
              std::deque<typename MonoidI::m_carrier>(l.begin() + 1, l.end());
          const auto &m_op0 = MonoidI::m_op;
          _stack.emplace_back(_after_mfold{x});
          _stack.emplace_back(_call{std::move(rest)});
        }
      } else {
        auto [x] = std::move(std::get<_after_mfold>(_popped));
        _stack.pop_back();
        const auto &m_op0 = MonoidI::m_op;
        _result = m_op0(std::move(x), std::move(_result));
      }
    }
    return _result;
  }

  static inline const uint64_t test_fold_add =
      crane::any_cast<uint64_t>(mfold<nat_monoid>([](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(UINT64_C(1), [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(UINT64_C(2), [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(UINT64_C(3), std::deque<uint64_t>{})))));
};
