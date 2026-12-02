#include "functor_comp.h"

FunctorComp::Stack::t FunctorComp::Stack::push(uint64_t x,
                                               const List<uint64_t> &s) {
  return List<uint64_t>::cons(x, s);
}

std::optional<std::pair<uint64_t, FunctorComp::Stack::t>>
FunctorComp::Stack::pop(const List<uint64_t> &s) {
  if (std::holds_alternative<List<uint64_t>::Nil>(s.v())) {
    return std::optional<std::pair<uint64_t, List<uint64_t>>>();
  } else {
    const auto &[x, rest] = std::get<List<uint64_t>::Cons>(s.v());
    return std::make_optional<std::pair<uint64_t, List<uint64_t>>>(
        std::make_pair(x, *rest));
  }
}

uint64_t FunctorComp::Stack::size(const FunctorComp::Stack::t &x) {
  return x.length();
}

FunctorComp::Queue::t
FunctorComp::Queue::push(uint64_t x,
                         std::pair<List<uint64_t>, List<uint64_t>> q) {
  auto [front, back] = std::move(q);
  return std::make_pair(std::move(front),
                        List<uint64_t>::cons(x, std::move(back)));
}

std::optional<std::pair<uint64_t, FunctorComp::Queue::t>>
FunctorComp::Queue::pop(std::pair<List<uint64_t>, List<uint64_t>> q) {
  auto [front, back] = std::move(q);
  if (std::holds_alternative<List<uint64_t>::Nil>(front.v_mut())) {
    auto &&_sv0 = back.rev();
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
      return std::optional<
          std::pair<uint64_t, std::pair<List<uint64_t>, List<uint64_t>>>>();
    } else {
      const auto &[x, rest] = std::get<List<uint64_t>::Cons>(_sv0.v());
      return std::make_optional<
          std::pair<uint64_t, std::pair<List<uint64_t>, List<uint64_t>>>>(
          std::make_pair(x, std::make_pair(*rest, List<uint64_t>::nil())));
    }
  } else {
    auto &[x, rest] = std::get<List<uint64_t>::Cons>(front.v_mut());
    return std::make_optional<
        std::pair<uint64_t, std::pair<List<uint64_t>, List<uint64_t>>>>(
        std::make_pair(std::move(x), std::make_pair(*rest, std::move(back))));
  }
}

uint64_t
FunctorComp::Queue::size(const std::pair<List<uint64_t>, List<uint64_t>> &q) {
  const auto &[front, back] = q;
  return front.length() + back.length();
}
