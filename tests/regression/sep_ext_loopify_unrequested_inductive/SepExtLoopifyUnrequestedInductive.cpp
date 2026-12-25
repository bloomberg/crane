#include "SepExtLoopifyUnrequestedInductive.h"
#include <utility>
#include <variant>

#include "Datatypes.h"
#include "SepExtLoopifyInstr.h"
#include "SepExtLoopifyOps.h"
#include "SepExtLoopifyTree.h"

namespace SepExtLoopifyUnrequestedInductive {
Datatypes::List<SepExtLoopifyInstr::Instr>
SepExtLoopifyUnrequestedInductive::compile(const SepExtLoopifyTree::Tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const SepExtLoopifyTree::Tree *t;
  };

  struct _after_first_compile {
    SepExtLoopifyOps::Op o;
    const SepExtLoopifyTree::Tree *r;
  };

  struct _after_second_compile {
    SepExtLoopifyOps::Op o;
    Datatypes::List<SepExtLoopifyInstr::Instr> compile_l;
  };

  using _frame =
      std::variant<_call, _after_first_compile, _after_second_compile>;
  Datatypes::List<SepExtLoopifyInstr::Instr> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const SepExtLoopifyTree::Tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<SepExtLoopifyTree::Tree::Leaf>(t.v())) {
        _result = Datatypes::List<SepExtLoopifyInstr::Instr>::nil();
      } else {
        const auto &[o, l, r] = std::get<SepExtLoopifyTree::Tree::Node>(t.v());
        _stack.emplace_back(_after_first_compile{o, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_compile>(_popped)) {
      const SepExtLoopifyTree::Tree &r =
          *std::get<_after_first_compile>(_popped).r;
      auto [o, _] = std::move(std::get<_after_first_compile>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_compile{o, std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      auto [o, compile_l] = std::move(std::get<_after_second_compile>(_popped));
      _stack.pop_back();
      _result = compile_l.app(Datatypes::List<SepExtLoopifyInstr::Instr>::cons(
          SepExtLoopifyInstr::Instr::ia(o), std::move(_result)));
    }
  }
  return _result;
}
} // namespace SepExtLoopifyUnrequestedInductive
