#include "thread_handle_semantics.h"

void ThreadHandleSemantics::work(uint64_t) {}

uint64_t ThreadHandleSemantics::never_joined(uint64_t n) {
  std::shared_future<void> _x =
      std::async(
          std::launch::async,
          [](auto f, auto a) { f(std::move(a)); },
          work,
          n)
          .share();
  return n;
}

uint64_t ThreadHandleSemantics::joined_twice(uint64_t n) {
  std::shared_future<void> t =
      std::async(
          std::launch::async,
          [](auto f, auto a) { f(std::move(a)); },
          work,
          n)
          .share();
  t.wait();
  t.wait();
  return n;
}

List<std::shared_future<void>>
ThreadHandleSemantics::spawn_all(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return List<std::shared_future<void>>::nil();
  } else {
    const auto &[x, t] = std::get<List<uint64_t>::Cons>(l.v());
    std::shared_future<void> h =
        std::async(
            std::launch::async,
            [](auto f, auto a) { f(std::move(a)); },
            work,
            x)
            .share();
    return List<std::shared_future<void>>::cons(std::move(h), spawn_all(*t));
  }
}

void ThreadHandleSemantics::join_all(const List<std::shared_future<void>> &l) {
  if (std::holds_alternative<List<std::shared_future<void>>::Nil>(l.v())) {
    return;
  } else {
    const auto &[h, t] = std::get<List<std::shared_future<void>>::Cons>(l.v());
    h.wait();
    join_all(*t);
  }
}
