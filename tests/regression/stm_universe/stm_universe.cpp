#include "stm_universe.h"

uint64_t STMUniverse::basic_read(uint64_t x) {
  stm::TVar<uint64_t> c =
      stm::atomically([&] { return stm::newTVar<uint64_t>(x); });
  return stm::atomically([&] { return stm::readTVar(c); });
}

uint64_t STMUniverse::basic_write(uint64_t x) {
  stm::TVar<uint64_t> c =
      stm::atomically([&] { return stm::newTVar<uint64_t>(UINT64_C(0)); });
  stm::atomically([&] { return stm::writeTVar(c, x); });
  return stm::atomically([&] { return stm::readTVar(c); });
}

uint64_t STMUniverse::increment(uint64_t x) {
  stm::TVar<uint64_t> c =
      stm::atomically([&] { return stm::newTVar<uint64_t>(x); });
  stm::atomically([&] {
    return STM::template modify_tvar<uint64_t, uint64_t>(
        c, [](uint64_t x0) { return (x0 + 1); });
  });
  return stm::atomically([&] { return stm::readTVar(c); });
}

uint64_t STMUniverse::write_read(uint64_t x) {
  stm::TVar<uint64_t> c =
      stm::atomically([&] { return stm::newTVar<uint64_t>(UINT64_C(0)); });
  return stm::atomically([&] {
    return [&]() {
      stm::writeTVar(c, x);
      return stm::readTVar(c);
    }();
  });
}

void STMUniverse::stm_enqueue(const stm::TVar<List<uint64_t>> &q, uint64_t x) {
  List<uint64_t> xs = stm::readTVar(q);
  stm::writeTVar(q, xs.app(List<uint64_t>::cons(x, List<uint64_t>::nil())));
}

uint64_t STMUniverse::stm_dequeue(const stm::TVar<List<uint64_t>> &q) {
  List<uint64_t> xs = stm::readTVar(q);
  if (std::holds_alternative<typename List<uint64_t>::Nil>(xs.v_mut())) {
    return stm::retry<uint64_t>();
  } else {
    auto &[a0, a1] = std::get<typename List<uint64_t>::Cons>(xs.v_mut());
    stm::writeTVar(q, *a1);
    return std::move(a0);
  }
}

std::optional<uint64_t>
STMUniverse::stm_tryDequeue(const stm::TVar<List<uint64_t>> &q) {
  auto _once1 = [&]() {
    uint64_t v = stm_dequeue(q);
    return std::make_optional<uint64_t>(v);
  }();
  auto _once2 = std::optional<uint64_t>();
  return stm::orElse<std::optional<uint64_t>>(std::move(_once1),
                                              std::move(_once2));
}

uint64_t STMUniverse::io_queue_roundtrip(uint64_t x, uint64_t y) {
  stm::TVar<List<uint64_t>> q = stm::atomically(
      [&] { return stm::newTVar<List<uint64_t>>(List<uint64_t>::nil()); });
  stm::atomically([&] {
    return [&]() {
      stm_enqueue(q, x);
      stm_enqueue(q, y);
      return std::monostate{};
    }();
  });
  return stm::atomically([&] { return stm_dequeue(std::move(q)); });
}

uint64_t STMUniverse::stm_orElse_retry_example() {
  stm::TVar<List<uint64_t>> q =
      stm::newTVar<List<uint64_t>>(List<uint64_t>::nil());
  return stm::orElse<uint64_t>(stm_dequeue(std::move(q)), UINT64_C(42));
}
