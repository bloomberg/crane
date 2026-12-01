#include "stm.h"

uint64_t STMTest::basic_read(uint64_t x) {
  stm::TVar<uint64_t> c =
      stm::atomically([&] { return stm::newTVar<uint64_t>(x); });
  return stm::atomically([&] { return stm::readTVar(c); });
}

uint64_t STMTest::basic_write(uint64_t x) {
  stm::TVar<uint64_t> c =
      stm::atomically([&] { return stm::newTVar<uint64_t>(UINT64_C(0)); });
  stm::atomically([&] { return stm::writeTVar(c, x); });
  return stm::atomically([&] { return stm::readTVar(c); });
}

uint64_t STMTest::increment(uint64_t x) {
  stm::TVar<uint64_t> c =
      stm::atomically([&] { return stm::newTVar<uint64_t>(x); });
  stm::atomically([&] {
    return STM::template modify_tvar<uint64_t, uint64_t>(
        c, [](uint64_t x0) { return (x0 + 1); });
  });
  return stm::atomically([&] { return stm::readTVar(c); });
}

uint64_t STMTest::write_read(uint64_t x) {
  stm::TVar<uint64_t> c =
      stm::atomically([&] { return stm::newTVar<uint64_t>(UINT64_C(0)); });
  return stm::atomically([&] {
    return [&]() {
      stm::writeTVar(c, x);
      return stm::readTVar(c);
    }();
  });
}

void STMTest::stm_enqueue(const stm::TVar<List<uint64_t>> &q, uint64_t x) {
  List<uint64_t> xs = stm::readTVar(q);
  stm::writeTVar(q, xs.app(List<uint64_t>::cons(x, List<uint64_t>::nil())));
}

uint64_t STMTest::stm_dequeue(const stm::TVar<List<uint64_t>> &q) {
  List<uint64_t> xs = stm::readTVar(q);
  if (std::holds_alternative<typename List<uint64_t>::Nil>(xs.v_mut())) {
    return stm::retry<uint64_t>();
  } else {
    auto &[a0, a1] = std::get<typename List<uint64_t>::Cons>(xs.v_mut());
    stm::writeTVar(q, *a1);
    return std::move(a0);
  }
}

uint64_t STMTest::stm_tryDequeue(const stm::TVar<List<uint64_t>> &q,
                                 uint64_t dflt) {
  return stm::orElse<uint64_t>(stm_dequeue(q), dflt);
}

uint64_t STMTest::io_queue_roundtrip(uint64_t x, uint64_t y) {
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

uint64_t STMTest::stm_orElse_retry_example() {
  stm::TVar<List<uint64_t>> q =
      stm::newTVar<List<uint64_t>>(List<uint64_t>::nil());
  return stm::orElse<uint64_t>(stm_dequeue(std::move(q)), UINT64_C(42));
}

uint64_t STMTest::io_orElse_retry_example() {
  return stm::atomically([&] { return stm_orElse_retry_example(); });
}
