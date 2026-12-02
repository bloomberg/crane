#include "local_cofix_without_parameters.h"

uint64_t
LocalCofixWithoutParameters::hd(const LocalCofixWithoutParameters::stream &s) {
  const auto &[x, _] =
      std::get<LocalCofixWithoutParameters::stream::Cons>(s.v());
  return x;
}

List<uint64_t> LocalCofixWithoutParameters::take(
    uint64_t k, const LocalCofixWithoutParameters::stream &s) {
  if (k == 0) {
    return List<uint64_t>::nil();
  }
  uint64_t k_ = k - 1;
  const auto &[x, t] =
      std::get<LocalCofixWithoutParameters::stream::Cons>(s.v());
  return List<uint64_t>::cons(x, take(k_, t));
}

LocalCofixWithoutParameters::stream
LocalCofixWithoutParameters::zeros_or(bool b) {
  if (b) {
    auto z_impl = [](auto &_self_z,
                     std::monostate) -> LocalCofixWithoutParameters::stream {
      return stream::lazy_(
          [=]() mutable -> LocalCofixWithoutParameters::stream::Cons {
            return {UINT64_C(0), _self_z(_self_z, std::monostate{})};
          });
    };
    std::monostate u0 = std::monostate{};
    return z_impl(z_impl, u0);
  }
  auto o_impl =
      [](auto &_self_o, std::monostate) -> LocalCofixWithoutParameters::stream {
        return stream::lazy_(
            [=]() mutable -> LocalCofixWithoutParameters::stream::Cons {
              return {UINT64_C(1), _self_o(_self_o, std::monostate{})};
            });
      };
  std::monostate u1 = std::monostate{};
  return o_impl(o_impl, u1);
}

LocalCofixWithoutParameters::stream
LocalCofixWithoutParameters::ones_then(const List<uint64_t> &l) {
  return l.template fold_right<LocalCofixWithoutParameters::stream>(
      [](uint64_t x, const LocalCofixWithoutParameters::stream &x0) {
        return stream::cons(x, x0);
      },
      []() {
        auto o_impl =
            [](auto &_self_o,
               std::monostate) -> LocalCofixWithoutParameters::stream {
              return stream::lazy_(
                  [=]() mutable -> LocalCofixWithoutParameters::stream::Cons {
                    return {UINT64_C(1), _self_o(_self_o, std::monostate{})};
                  });
            };
        auto o = [=, o_impl = std::move(o_impl)](std::monostate u)
            -> LocalCofixWithoutParameters::stream {
          return o_impl(o_impl, u);
        };
        return o(std::monostate{});
      }());
}
