#include "effect_poly.h"

uint64_t EffectPoly::test_map_result() {
  return map_result<uint64_t, uint64_t>(
      [](uint64_t x) { return x + 1; },
      [](std::monostate) { return UINT64_C(41); });
}

uint64_t EffectPoly::test_lift_nat() { return lift_pure<uint64_t>(42); }

std::string EffectPoly::test_lift_string() {
  return lift_pure<std::string>("hello");
}

bool EffectPoly::test_lift_bool() { return lift_pure<bool>(true); }

void EffectPoly::test_when() {
  when_(true, [](std::monostate) {
    std::cout << "guarded" << '\n';
    return std::monostate{};
  });
}

void EffectPoly::test_unless() {
  unless(false, [](std::monostate) {
    std::cout << "unguarded" << '\n';
    return std::monostate{};
  });
}

void EffectPoly::sequence_void(
    const List<crane::fn<std::monostate(std::monostate)>> &actions) {
  if (std::holds_alternative<
          List<crane::fn<std::monostate(std::monostate)>>::Nil>(actions.v())) {
    return;
  }
  const auto &[a, rest] =
      std::get<List<crane::fn<std::monostate(std::monostate)>>::Cons>(
          actions.v());
  a(std::monostate{});
  sequence_void(*rest);
}

void EffectPoly::test_sequence_void() {
  sequence_void(List<crane::fn<std::monostate(std::monostate)>>::cons(
      [](std::monostate) {
        std::cout << "a" << '\n';
        return std::monostate{};
      },
      List<crane::fn<std::monostate(std::monostate)>>::cons(
          [](std::monostate) {
            std::cout << "b" << '\n';
            return std::monostate{};
          },
          List<crane::fn<std::monostate(std::monostate)>>::nil())));
}

uint64_t EffectPoly::sum_with_logging(uint64_t acc, uint64_t n) {
  std::cout << "adding" << '\n';
  return acc + n;
}

uint64_t EffectPoly::test_fold() {
  return fold_m<uint64_t, uint64_t>(sum_with_logging, 0,
                                    List<uint64_t>::of({1, 2, 3}));
}

std::pair<std::string, std::string> EffectPoly::read_two_lines() {
  std::string a;
  std::getline(std::cin, a);
  std::string b;
  std::getline(std::cin, b);
  return std::make_pair(std::move(a), std::move(b));
}

int64_t EffectPoly::chain_types() {
  std::cout << "enter a number:" << '\n';
  std::string line;
  std::getline(std::cin, line);
  return static_cast<int64_t>(std::string_view{line}.size());
}
