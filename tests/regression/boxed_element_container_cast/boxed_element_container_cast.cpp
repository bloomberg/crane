#include "boxed_element_container_cast.h"

BoxedElementContainerCast::nt_semty
BoxedElementContainerCast::sample_nt(BoxedElementContainerCast::Nonterminal x) {
  switch (x) {
  case Nonterminal::VALUE: {
    return val::vnull();
  }
  case Nonterminal::OBJ: {
    return crane::cons(
        std::make_pair(
            crane::obj(std::string(
                1, static_cast<char>((true ? 1 : 0) | (true ? 2 : 0) |
                                     (false ? 4 : 0) | (true ? 8 : 0) |
                                     (false ? 16 : 0) | (true ? 32 : 0) |
                                     (true ? 64 : 0) | (false ? 128 : 0))) +
                       std::string()),
            crane::obj(val::vnull())),
        crane::cons(
            std::make_pair(
                crane::obj(std::string(
                    1, static_cast<char>((false ? 1 : 0) | (false ? 2 : 0) |
                                         (true ? 4 : 0) | (true ? 8 : 0) |
                                         (false ? 16 : 0) | (true ? 32 : 0) |
                                         (true ? 64 : 0) | (false ? 128 : 0))) +
                           std::string()),
                crane::obj(val::vnull())),
            crane::list<crane::obj>{}));
  }
  default:
    std::unreachable();
  }
}

BoxedElementContainerCast::symbol_semty
BoxedElementContainerCast::sample_symbol(
    const BoxedElementContainerCast::symbol &s) {
  if (std::holds_alternative<BoxedElementContainerCast::symbol::T>(s.v())) {
    return sample_t;
  } else {
    const auto &[x] = std::get<BoxedElementContainerCast::symbol::NT>(s.v());
    return sample_nt(x);
  }
}

BoxedElementContainerCast::symbols_semty
BoxedElementContainerCast::sample_symbols(
    const crane::list<BoxedElementContainerCast::symbol> &ys) {
  if (ys.empty()) {
    return std::monostate{};
  }
  const BoxedElementContainerCast::symbol &y = ys.front();
  crane::list<BoxedElementContainerCast::symbol> ys_ = ys.tail();
  return std::make_pair(crane::obj(sample_symbol(y)),
                        crane::obj(sample_symbols(ys_)));
}

bool BoxedElementContainerCast::run_entry(
    const SigT<std::pair<BoxedElementContainerCast::Nonterminal,
                         crane::list<BoxedElementContainerCast::symbol>>,
               std::pair<crane::obj, crane::obj>> &e) {
  const auto &[x, p] = e;
  const auto &[_, ys] = x;
  const auto &[pr, _] = p;
  return crane::any_cast<bool>(crane::any_cast<
      crane::fn<crane::obj(crane::obj)>>(pr)(sample_symbols(ys)));
}

uint64_t
BoxedElementContainerCast::size_of(BoxedElementContainerCast::Nonterminal x,
                                   BoxedElementContainerCast::nt_semty v) {
  switch (x) {
  case Nonterminal::VALUE: {
    auto &&_sv = crane::any_cast<BoxedElementContainerCast::val>(std::move(v));
    if (std::holds_alternative<BoxedElementContainerCast::val::VAssoc>(
            _sv.v_mut())) {
      auto &[l] = std::get<BoxedElementContainerCast::val::VAssoc>(_sv.v_mut());
      return Datatypes::length<
          std::pair<std::string, BoxedElementContainerCast::val>>(l);
    } else if (std::holds_alternative<BoxedElementContainerCast::val::VStr>(
                   _sv.v_mut())) {
      return 100;
    } else {
      return 0;
    }
    break;
  }
  case Nonterminal::OBJ: {
    return Datatypes::length<
        std::pair<std::string, BoxedElementContainerCast::val>>(
        crane_container_cast<
            crane::list<std::pair<std::string,
                                  BoxedElementContainerCast::val>>>(
            crane::any_cast<crane::list<crane::obj>>(std::move(v))));
  }
  default:
    std::unreachable();
  }
}

uint64_t BoxedElementContainerCast::action_size(
    const SigT<std::pair<BoxedElementContainerCast::Nonterminal,
                         crane::list<BoxedElementContainerCast::symbol>>,
               std::pair<crane::obj, crane::obj>> &e) {
  const auto &[x0, p] = e;
  const auto &[x, ys] = x0;
  const auto &[_, act] = p;
  return size_of(x, crane::any_cast<crane::fn<crane::obj(crane::obj)>>(act)(
                        sample_symbols(ys)));
}
