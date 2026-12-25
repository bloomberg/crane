#include "SepExtLoopifyAliasField.h"
#include <utility>
#include <variant>

#include "Datatypes.h"
#include "SepExtAliasFieldInstr.h"
#include "SepExtAliasFieldOps.h"
#include "SepExtAliasFieldTree.h"

namespace SepExtLoopifyAliasField {
Datatypes::List<SepExtAliasFieldInstr::Instr>
SepExtLoopifyAliasField::compile(const SepExtAliasFieldTree::Tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const SepExtAliasFieldTree::Tree *t;
  };

  struct _after_first_compile {
    SepExtAliasFieldOps::Op o;
    SepExtAliasFieldOps::Box<SepExtAliasFieldOps::Op> b;
    const SepExtAliasFieldTree::Tree *r;
  };

  struct _after_second_compile {
    SepExtAliasFieldOps::Op o;
    SepExtAliasFieldOps::Box<SepExtAliasFieldOps::Op> b;
    Datatypes::List<SepExtAliasFieldInstr::Instr> compile_l;
  };

  using _frame =
      std::variant<_call, _after_first_compile, _after_second_compile>;
  Datatypes::List<SepExtAliasFieldInstr::Instr> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const SepExtAliasFieldTree::Tree &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<SepExtAliasFieldTree::Tree::Leaf>(t.v())) {
        _result = Datatypes::List<SepExtAliasFieldInstr::Instr>::nil();
      } else {
        const auto &[o, b, l, r] =
            std::get<SepExtAliasFieldTree::Tree::Node>(t.v());
        _stack.emplace_back(_after_first_compile{o, b, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_compile>(_popped)) {
      const SepExtAliasFieldTree::Tree &r =
          *std::get<_after_first_compile>(_popped).r;
      auto [o, b, _] = std::move(std::get<_after_first_compile>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _after_second_compile{o, std::move(b), std::move(_result)});
      _stack.emplace_back(_call{&r});
    } else {
      auto [o, b, compile_l] =
          std::move(std::get<_after_second_compile>(_popped));
      _stack.pop_back();
      _result =
          compile_l.app(Datatypes::List<SepExtAliasFieldInstr::Instr>::cons(
              SepExtAliasFieldInstr::Instr::ia(o, std::move(b)),
              std::move(_result)));
    }
  }
  return _result;
}
} // namespace SepExtLoopifyAliasField
