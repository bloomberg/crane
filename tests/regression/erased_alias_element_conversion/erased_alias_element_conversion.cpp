#include "erased_alias_element_conversion.h"

List<ErasedAliasElementConversion::D::token>
ErasedAliasElementConversion::tokens(
    uint64_t n,
    List<SigT<bool, ErasedAliasElementConversion::Concrete::payload>> acc) {
  List<SigT<bool, ErasedAliasElementConversion::Concrete::payload>> cur_acc =
      std::move(acc);
  while (n != 0) {
    cur_acc =
        List<SigT<bool, ErasedAliasElementConversion::Concrete::payload>>::cons(
            token0, std::move(cur_acc));
    --n;
  }
  return cur_acc;
}

ErasedAliasElementConversion::tree<ErasedAliasElementConversion::D::token>
ErasedAliasElementConversion::left_tree(
    uint64_t n,
    ErasedAliasElementConversion::tree<
        SigT<bool, ErasedAliasElementConversion::Concrete::payload>> acc) {
  ErasedAliasElementConversion::tree<
      SigT<bool, ErasedAliasElementConversion::Concrete::payload>> cur_acc =
      std::move(acc);
  while (n != 0) {
    cur_acc = tree<SigT<bool,
                        ErasedAliasElementConversion::Concrete::payload>>::node(
        std::move(cur_acc), token0,
        tree<SigT<bool,
                  ErasedAliasElementConversion::Concrete::payload>>::leaf());
    --n;
  }
  return cur_acc;
}

ErasedAliasElementConversion::tree<ErasedAliasElementConversion::D::token>
ErasedAliasElementConversion::right_tree(
    uint64_t n,
    ErasedAliasElementConversion::tree<
        SigT<bool, ErasedAliasElementConversion::Concrete::payload>> acc) {
  ErasedAliasElementConversion::tree<
      SigT<bool, ErasedAliasElementConversion::Concrete::payload>> cur_acc =
      std::move(acc);
  while (n != 0) {
    cur_acc =
        tree<SigT<bool, ErasedAliasElementConversion::Concrete::payload>>::node(
            tree<SigT<bool,
                      ErasedAliasElementConversion::Concrete::payload>>::leaf(),
            token0, std::move(cur_acc));
    --n;
  }
  return cur_acc;
}

uint64_t ErasedAliasElementConversion::count(
    const List<SigT<ErasedAliasElementConversion::Concrete::terminal,
                    ErasedAliasElementConversion::Concrete::value>> &xs) {
  return D::count(xs);
}

uint64_t ErasedAliasElementConversion::left_length(
    const ErasedAliasElementConversion::tree<
        SigT<bool, ErasedAliasElementConversion::Concrete::payload>> &t) {
  return D::left_length(t, UINT64_C(0));
}

uint64_t ErasedAliasElementConversion::right_length(
    const ErasedAliasElementConversion::tree<
        SigT<bool, ErasedAliasElementConversion::Concrete::payload>> &t) {
  return D::right_length(t, UINT64_C(0));
}

uint64_t ErasedAliasElementConversion::list_run(uint64_t n) {
  return count(tokens(
      n,
      List<SigT<bool,
                ErasedAliasElementConversion::Concrete::payload>>::nil()));
}

uint64_t ErasedAliasElementConversion::left_run(uint64_t n) {
  return left_length(left_tree(
      n,
      tree<SigT<bool,
                ErasedAliasElementConversion::Concrete::payload>>::leaf()));
}

uint64_t ErasedAliasElementConversion::right_run(uint64_t n) {
  return right_length(right_tree(
      n,
      tree<SigT<bool,
                ErasedAliasElementConversion::Concrete::payload>>::leaf()));
}
