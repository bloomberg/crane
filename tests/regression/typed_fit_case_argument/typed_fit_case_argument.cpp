#include "typed_fit_case_argument.h"

uint64_t TypedFitCaseArgument::via_method(bool b) {
  return sz_tree::sz(b ? tree::leaf()
                       : tree::node(tree::leaf(), 0, tree::leaf()));
}

uint64_t TypedFitCaseArgument::via_local_fix(uint64_t n) {
  return [&]() {
    auto go = [&](const List<bool> &l,
                  List<crane::fn<uint64_t(uint64_t)>> acc)
        -> List<crane::fn<uint64_t(uint64_t)>> {
      const List<bool> *cur_l = &l;
      while (const auto *c = std::get_if<List<bool>::Cons>(&cur_l->v())) {
        const auto &[_, r] = *c;
        cur_l = r.get();
      }
      return acc;
    };
    return go(
        [&]() -> List<bool> {
          return n == 0 ? List<bool>::nil()
                        : List<bool>::cons(true, List<bool>::nil());
        }(),
        List<crane::fn<uint64_t(uint64_t)>>::nil());
  }().length();
}

TypedFitCaseArgument::r3 TypedFitCaseArgument::via_record(const List<bool> &l) {
  return r3{0, std::holds_alternative<List<bool>::Nil>(l.v())
                ? List<uint64_t>::nil()
                : List<uint64_t>::cons(1, List<uint64_t>::nil()),
            true};
}

uint64_t TypedFitCaseArgument::via_record_len(const List<bool> &l) {
  return via_record(l).rb.length();
}

uint64_t TypedFitCaseArgument::plain_f(const TypedFitCaseArgument::tree &t) {
  if (std::holds_alternative<TypedFitCaseArgument::tree::Leaf>(t.v())) {
    return 1;
  }
  return 2;
}

uint64_t TypedFitCaseArgument::plain(bool b) {
  return plain_f(b ? tree::leaf() : tree::node(tree::leaf(), 0, tree::leaf()));
}
