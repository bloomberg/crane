#include "guard_compare_shared.h"

Comparison GuardCompareShared::tcompare(const GuardCompareShared::tree &a,
                                        const GuardCompareShared::tree &b) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const GuardCompareShared::tree *b;
    const GuardCompareShared::tree *a;
  };

  struct _after_first_tcompare {
    uint64_t x1;
    const GuardCompareShared::tree *r1;
    uint64_t x2;
    const GuardCompareShared::tree *r2;
  };

  using _frame = std::variant<_call, _after_first_tcompare>;
  Comparison _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&b, &a});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (crane::holds_alternative<_call>(_popped)) {
      const GuardCompareShared::tree &b = *crane::get<_call>(_popped).b;
      const GuardCompareShared::tree &a = *crane::get<_call>(_popped).a;
      _stack.pop_back();
      if (b.v().same_as(a.v())) {
        _result = Comparison::EQ;
      } else {
        if (crane::holds_alternative<GuardCompareShared::tree::Leaf>(a.v())) {
          if (crane::holds_alternative<GuardCompareShared::tree::Leaf>(b.v())) {
            _result = Comparison::EQ;
          } else {
            _result = Comparison::LT;
          }
        } else {
          const auto &[l1, x1, r1] =
              crane::get<GuardCompareShared::tree::Node>(a.v());
          if (crane::holds_alternative<GuardCompareShared::tree::Leaf>(b.v())) {
            _result = Comparison::GT;
          } else {
            const auto &[l2, x2, r2] =
                crane::get<GuardCompareShared::tree::Node>(b.v());
            _stack.emplace_back(
                _after_first_tcompare{x1, r1.get(), x2, r2.get()});
            _stack.emplace_back(_call{l2.get(), l1.get()});
          }
        }
      }
    } else {
      const GuardCompareShared::tree &r1 =
          *crane::get<_after_first_tcompare>(_popped).r1;
      const GuardCompareShared::tree &r2 =
          *crane::get<_after_first_tcompare>(_popped).r2;
      auto [x1, _, x2, _] =
          std::move(crane::get<_after_first_tcompare>(_popped));
      _stack.pop_back();
      Comparison _tmp1 = _result;
      switch (_tmp1) {
      case Comparison::EQ: {
        switch ((x1 < x2 ? Comparison::LT
                         : (x2 < x1 ? Comparison::GT : Comparison::EQ))) {
        case Comparison::EQ: {
          _stack.emplace_back(_call{&r2, &r1});
          break;
        }
        case Comparison::LT: {
          _result = Comparison::LT;
          break;
        }
        case Comparison::GT: {
          _result = Comparison::GT;
          break;
        }
        default:
          std::unreachable();
        }
        break;
      }
      case Comparison::LT: {
        _result = Comparison::LT;
        break;
      }
      case Comparison::GT: {
        _result = Comparison::GT;
        break;
      }
      default:
        std::unreachable();
      }
    }
  }
  return _result;
}

GuardCompareShared::tree GuardCompareShared::build(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<GuardCompareShared::tree> _root{};
  crane::shared_box<GuardCompareShared::tree> *_write = nullptr;
  while (n != 0) {
    auto _cell = GuardCompareShared::tree::Node(
        nullptr, n,
        crane::shared_box<GuardCompareShared::tree>::make(tree::leaf()));
    GuardCompareShared::tree &_node =
        _write ? *(*_write = crane::shared_box<GuardCompareShared::tree>::make(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &crane::get<GuardCompareShared::tree::Node>(_node.v_mut()).a0;
    --n;
  }
  auto _value = tree::leaf();
  (_write ? *(*_write = crane::shared_box<GuardCompareShared::tree>::make(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
