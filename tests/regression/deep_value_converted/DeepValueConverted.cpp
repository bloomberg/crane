#include "DeepValueConverted.h"

#include "Datatypes.h"
#include "Specif.h"

namespace DeepValueConverted {
const D::token token0 =
    Specif::SigT<Concrete::terminal, Concrete::value>::existt(
        true, Concrete::Payload::payload0(1));

Datatypes::List<D::token>
tokens(uint64_t n, Datatypes::List<Specif::SigT<bool, Concrete::Payload>> acc) {
  Datatypes::List<Specif::SigT<bool, Concrete::Payload>> cur_acc =
      std::move(acc);
  while (n != 0) {
    cur_acc = Datatypes::List<Specif::SigT<bool, Concrete::Payload>>::cons(
        token0, std::move(cur_acc));
    --n;
  }
  return cur_acc;
}

Tree<D::token> left_tree(uint64_t n,
                         Tree<Specif::SigT<bool, Concrete::Payload>> acc) {
  Tree<Specif::SigT<bool, Concrete::Payload>> cur_acc = std::move(acc);
  while (n != 0) {
    cur_acc = Tree<Specif::SigT<bool, Concrete::Payload>>::node(
        std::move(cur_acc), token0,
        Tree<Specif::SigT<bool, Concrete::Payload>>::leaf());
    --n;
  }
  return cur_acc;
}

Tree<D::token> right_tree(uint64_t n,
                          Tree<Specif::SigT<bool, Concrete::Payload>> acc) {
  Tree<Specif::SigT<bool, Concrete::Payload>> cur_acc = std::move(acc);
  while (n != 0) {
    cur_acc = Tree<Specif::SigT<bool, Concrete::Payload>>::node(
        Tree<Specif::SigT<bool, Concrete::Payload>>::leaf(), token0,
        std::move(cur_acc));
    --n;
  }
  return cur_acc;
}

uint64_t
count(const Datatypes::List<Specif::SigT<Concrete::terminal,
                                         Concrete::value>> &xs) {
  return D::count(xs);
}

uint64_t list_run(uint64_t n) {
  return count(
      tokens(n, Datatypes::List<Specif::SigT<bool, Concrete::Payload>>::nil()));
}

uint64_t left_run(uint64_t n) {
  return left_tree(n,
                   Tree<Specif::SigT<bool,
                                     Concrete::Payload>>::leaf())
      .left_length();
}

uint64_t right_run(uint64_t n) {
  return right_tree(n,
                    Tree<Specif::SigT<bool,
                                      Concrete::Payload>>::leaf())
      .right_length();
}
} // namespace DeepValueConverted
