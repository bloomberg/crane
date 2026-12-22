// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// Every connection here is within this machine, to a port that was free.
#include <net.h>

#include <chrono>
#include <cstdint>
#include <iostream>
#include <memory>
#include <optional>
#include <string>
#include <thread>

namespace {

int testStatus = 0;

void aSsErT(bool condition, const char *message, int line) {
  if (condition) {
    std::cout << "Error " __FILE__ "(" << line << "): " << message
              << "    (failed)" << std::endl;
    if (testStatus >= 0 && testStatus <= 100) {
      ++testStatus;
    }
  }
}

#define CHECK(X) aSsErT(!(X), #X, __LINE__)

using T = NetTest;
using Socket = std::shared_ptr<int>;
using Bytes = std::optional<std::string>;

const std::string here = "127.0.0.1";

// Two ends of a connection.
struct Pair {
  Socket listener = T::listening(here, 0).value();
  Socket client = T::connecting(here, T::port_of(listener)).value();
  Socket server = T::accepting(listener).value();
};

void test_connecting() {
  const auto l = T::listening(here, 0);
  CHECK(l.has_value());
  const int64_t port = T::port_of(*l);
  CHECK(port > 0 && port <= 65535);
  CHECK(!T::listening(here, port)); // taken
  CHECK(T::connecting("localhost", port).has_value());
  T::stop(*l);
  T::stop(*l);
  CHECK(T::port_of(*l) == 0);
  CHECK(!T::accepting(*l));
  CHECK(!T::connecting(here, port));
  CHECK(T::listening(here, port).has_value()); // had again at once
  // Not ports, nor hosts.
  CHECK(!T::connecting(here, 65536 + port));
  CHECK(!T::connecting(here, INT64_MAX));
  CHECK(!T::listening(here, 65536));
  CHECK(!T::connecting("no such host", 80));
  CHECK(!T::listening("no such host", 0));
  CHECK(T::listening("", 0).has_value());
}

void test_talking() {
  const Pair p;
  CHECK(T::hear(p.client, 0) == Bytes("")); // no bytes are not waited for
  CHECK(T::say(p.client, std::string("a\0\xff\n", 4)));
  CHECK(T::hear_exactly(p.server, 4) == Bytes(std::string("a\0\xff\n", 4)));
  CHECK(T::say(p.server, "abc") && T::say(p.server, "def"));
  CHECK(T::hear(p.client, 0) == Bytes(""));
  CHECK(T::hear_exactly(p.client, 5) == Bytes("abcde"));
  CHECK(T::hear(p.client, INT64_MAX) == Bytes("f"));
  // One side finishes, the other goes on.
  CHECK(T::say(p.client, "last"));
  T::finish(p.client);
  CHECK(!T::say(p.client, "more"));
  CHECK(T::hear_all(p.server, 4) == Bytes("last"));
  CHECK(T::hear(p.server, 9) == Bytes(""));
  CHECK(T::hear_exactly(p.server, 1) == Bytes());
  CHECK(T::say(p.server, "still"));
  CHECK(T::hear_exactly(p.client, 5) == Bytes("still"));
  // More than the limit.
  CHECK(T::say(p.server, "12345"));
  T::hang_up(p.server);
  T::hang_up(p.server);
  CHECK(T::hear_all(p.client, 4) == Bytes());
  // Closed.
  CHECK(T::hear(p.server, 1) == Bytes() && !T::say(p.server, "x"));
  CHECK(T::hear(p.server, 0) == Bytes());
  CHECK(!T::patience(p.server, 1));
}

// A closed handle's number may become another's; its copies must not reach it.
void test_closed_stays_closed() {
  const Pair p;
  const Socket copy = p.client;
  T::hang_up(p.client);
  const Pair q;
  CHECK(!T::say(copy, "x"));
  T::hang_up(copy);
  CHECK(T::say(q.client, "y") && T::hear_exactly(q.server, 1) == Bytes("y"));
}

// The last copy gone closes it.
void test_last_copy() {
  Pair p;
  Socket copy = p.client;
  p.client.reset();
  CHECK(T::say(copy, "z"));
  copy.reset();
  CHECK(T::hear_all(p.server, 9) == Bytes("z"));
}

void test_patience() {
  const Pair p;
  CHECK(T::patience(p.server, 60));
  const auto start = std::chrono::steady_clock::now();
  CHECK(T::hear(p.server, 1) == Bytes());
  CHECK(std::chrono::steady_clock::now() - start >=
        std::chrono::milliseconds(40));
  // Nothing is lost by giving up.
  CHECK(T::patience(p.server, 0));
  CHECK(T::say(p.client, "late"));
  CHECK(T::hear_exactly(p.server, 4) == Bytes("late"));
  // Sending waits too, once nobody takes what is sent.
  CHECK(T::patience(p.client, 60));
  CHECK(!T::say(p.client, std::string(64 << 20, 'x')));
}

// Sending to one who is gone fails in time, and does not end the process.
void test_gone() {
  const Pair p;
  T::hang_up(p.server);
  bool sent = true;
  for (int i = 0; sent && i < 1000; ++i) {
    sent = T::say(p.client, "x");
    std::this_thread::sleep_for(std::chrono::milliseconds(1));
  }
  CHECK(!sent);
}

void test_echo() {
  const Socket l = T::listening(here, 0).value();
  uint64_t served = 0;
  std::thread server([&] { served = T::serve(3, l, 0); });
  const int64_t port = T::port_of(l);
  CHECK(T::ask(here, port, "hello") == Bytes("hello"));
  CHECK(T::ask(here, port, "") == Bytes(""));
  // More than fits on the way: one thread sends while another receives.
  std::string much;
  for (int i = 0; i < 5000000; ++i) {
    much.push_back(static_cast<char>(i * 7 + i / 251));
  }
  const Socket c = T::connecting(here, port).value();
  bool sent = false;
  std::thread sender([&] {
    sent = T::say(c, much);
    T::finish(c);
  });
  CHECK(T::hear_exactly(c, 1234567) == Bytes(much.substr(0, 1234567)));
  CHECK(T::hear_all(c, INT64_MAX) == Bytes(much.substr(1234567)));
  sender.join();
  server.join();
  CHECK(sent && served == 3);
}

// Handles close: many more connections than a process may have open.
void test_no_leak() {
  const Socket l = T::listening(here, 0).value();
  const int first = *l;
  for (int i = 0; i < 300; ++i) {
    const auto c = T::connecting(here, T::port_of(l));
    const auto s = T::accepting(l);
    CHECK(c && s && **c < first + 10 && **s < first + 10);
  }
}

} // namespace

int main() {
  test_connecting();
  test_talking();
  test_closed_stays_closed();
  test_last_copy();
  test_patience();
  test_gone();
  test_echo();
  test_no_leak();
  std::cout << (testStatus ? "FAIL" : "PASS") << ": net\n";
  return testStatus;
}
