#include "stored_action_performed_when_built.h"

uint64_t StoredActionPerformedWhenBuilt::of_option() {
  std::optional<crane::fn<std::monostate(std::monostate)>> o =
      std::make_optional<crane::fn<std::monostate(std::monostate)>>(
          crane::fn<std::monostate(std::monostate)>([](std::monostate) {
            std::cout << "x";
            return std::monostate{};
          }));
  {
    if (o.has_value()) {
      const crane::fn<std::monostate(std::monostate)> &m = *o;
      m(std::monostate{});
      m(std::monostate{});
    }
  }
  return 1;
}

uint64_t StoredActionPerformedWhenBuilt::of_pair() {
  std::pair<crane::fn<std::monostate(std::monostate)>,
            crane::fn<std::monostate(std::monostate)>> q = std::make_pair(
      crane::fn<std::monostate(std::monostate)>([](std::monostate) {
        std::cout << "x";
        return std::monostate{};
      }),
      crane::fn<std::monostate(std::monostate)>([](std::monostate) {
        std::cout << "y";
        return std::monostate{};
      }));
  q.second(std::monostate{});
  q.first(std::monostate{});
  q.first(std::monostate{});
  return 2;
}

void StoredActionPerformedWhenBuilt::perform(
    const List<crane::fn<std::monostate(std::monostate)>> &l) {
  if (std::holds_alternative<
          List<crane::fn<std::monostate(std::monostate)>>::Nil>(l.v())) {
    return;
  }
  const auto &[m, r] =
      std::get<List<crane::fn<std::monostate(std::monostate)>>::Cons>(l.v());
  m(std::monostate{});
  perform(*r);
}

uint64_t StoredActionPerformedWhenBuilt::of_list() {
  List<crane::fn<std::monostate(std::monostate)>> l =
      List<crane::fn<std::monostate(std::monostate)>>::cons(
          [](std::monostate) {
            std::cout << "x";
            return std::monostate{};
          },
          List<crane::fn<std::monostate(std::monostate)>>::cons(
              [](std::monostate) {
                std::cout << "y";
                return std::monostate{};
              },
              List<crane::fn<std::monostate(std::monostate)>>::nil()));
  perform(l);
  perform(l);
  return 3;
}

uint64_t StoredActionPerformedWhenBuilt::of_record() {
  StoredActionPerformedWhenBuilt::job j = job{
      [](std::monostate) {
        std::cout << "x";
        return std::monostate{};
      },
      4};
  std::cout << "z";
  j.run_it(std::monostate{});
  j.run_it(std::monostate{});
  return std::move(j).size;
}
