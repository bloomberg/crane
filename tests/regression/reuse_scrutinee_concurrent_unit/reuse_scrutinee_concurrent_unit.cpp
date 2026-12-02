#include "reuse_scrutinee_concurrent_unit.h"

ReuseScrutineeConcurrentUnit::lst
ReuseScrutineeConcurrentUnit::build(uint64_t n) {
  if (n == 0) {
    return lst::nil();
  }
  uint64_t k = n - 1;
  return lst::cons(k, build(k));
}

uint64_t
ReuseScrutineeConcurrentUnit::len(const ReuseScrutineeConcurrentUnit::lst &l) {
  if (std::holds_alternative<ReuseScrutineeConcurrentUnit::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[_, r] =
        std::get<ReuseScrutineeConcurrentUnit::lst::Cons>(l.v());
    return len(*r) + 1;
  }
}

uint64_t ReuseScrutineeConcurrentUnit::churn(
    uint64_t n, const ReuseScrutineeConcurrentUnit::lst &l) {
  if (n == 0) {
    return 0;
  }
  uint64_t k = n - 1;
  return len(lst::cons(UINT64_C(0), l)) + churn(k, l);
}

void ReuseScrutineeConcurrentUnit::worker(uint64_t n) {
  if (n == 0) {
    return;
  }
  uint64_t k = n - 1;
  {
    if (churn(100, shared) == 500) {
    } else {
      std::cout << std::string("wrong total") << '\n';
    }
  }
  worker(k);
}

void ReuseScrutineeConcurrentUnit::test() {
  std::shared_future<void> t1 =
      std::async(
          std::launch::async,
          [](auto f, auto a) { f(std::move(a)); },
          worker,
          UINT64_C(20))
          .share();
  std::shared_future<void> t2 =
      std::async(
          std::launch::async,
          [](auto f, auto a) { f(std::move(a)); },
          worker,
          UINT64_C(20))
          .share();
  t1.wait();
  t2.wait();
}

void ReuseScrutineeConcurrentUnit::run() { test(); }

uint64_t ReuseScrutineeConcurrentUnit::total() { return churn(10, shared); }
