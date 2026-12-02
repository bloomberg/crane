#include "stack_ops.h"

std::pair<std::optional<uint64_t>, StackOps::state_basic>
StackOps::pop_stack(const StackOps::state_basic &s) {
  auto &&_sv = s.stack_basic;
  if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
    return std::make_pair(std::optional<uint64_t>(), s);
  } else {
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(_sv.v());
    return std::make_pair(std::make_optional<uint64_t>(x), state_basic{*xs});
  }
}

bool StackOps::is_none(std::optional<uint64_t> o) {
  if (o.has_value()) {
    return false;
  }
  return true;
}

uint64_t StackOps::option_or_zero(std::optional<uint64_t> o) {
  if (o.has_value()) {
    const uint64_t &n = *o;
    return n;
  }
  return 0;
}

std::pair<std::optional<uint64_t>, StackOps::state_with_acc>
StackOps::pop_stack_acc(const StackOps::state_with_acc &s) {
  auto &&_sv = s.stack_with_acc;
  if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
    return std::make_pair(std::optional<uint64_t>(), s);
  } else {
    const auto &[a, rest] = std::get<List<uint64_t>::Cons>(_sv.v());
    return std::make_pair(std::make_optional<uint64_t>(a),
                          state_with_acc{*rest, s.acc});
  }
}

StackOps::state_basic StackOps::push_stack(const StackOps::state_basic &s,
                                           uint64_t addr) {
  auto &&_sv = s.stack_basic;
  if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
    return state_basic{List<uint64_t>::cons(addr, List<uint64_t>::nil())};
  } else {
    const auto &[x, l] = std::get<List<uint64_t>::Cons>(_sv.v());
    auto &&_sv0 = *l;
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
      return state_basic{List<uint64_t>::cons(
          addr, List<uint64_t>::cons(x, List<uint64_t>::nil()))};
    } else {
      const auto &[y, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
      return state_basic{List<uint64_t>::cons(
          addr, List<uint64_t>::cons(
                    x, List<uint64_t>::cons(y, List<uint64_t>::nil())))};
    }
  }
}

uint64_t StackOps::top_or_zero(const StackOps::state_basic &s) {
  auto &&_sv = s.stack_basic;
  if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
    return 0;
  } else {
    const auto &[x, _] = std::get<List<uint64_t>::Cons>(_sv.v());
    return x;
  }
}

StackOps::state_basic StackOps::push_stack_cap(const StackOps::state_basic &s,
                                               uint64_t addr) {
  List<uint64_t> new_stack = [&]() {
    auto &&_sv = s.stack_basic;
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
      return List<uint64_t>::cons(addr, List<uint64_t>::nil());
    } else {
      const auto &[a, l] = std::get<List<uint64_t>::Cons>(_sv.v());
      auto &&_sv0 = *l;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
        return List<uint64_t>::cons(
            addr, List<uint64_t>::cons(a, List<uint64_t>::nil()));
      } else {
        const auto &[b, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
        return List<uint64_t>::cons(
            addr, List<uint64_t>::cons(
                      a, List<uint64_t>::cons(b, List<uint64_t>::nil())));
      }
    }
  }();
  return state_basic{std::move(new_stack)};
}
