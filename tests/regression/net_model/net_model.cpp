#include "net_model.h"

std::pair<NetModelTest::handles, NetModelTest::answer>
NetModelTest::with_listener(const NetModelTest::handles &h,
                            const std::optional<std::shared_ptr<int>> &o) {
  if (o.has_value()) {
    const std::shared_ptr<int> &l = *o;
    return std::make_pair(
        handles{
            h.ls.app(List::list<std::shared_ptr<int>>::cons(
                l, List::list<std::shared_ptr<int>>::nil())),
            h.cs},
        answer::did(true));
  }
  return std::make_pair(h, answer::did(false));
}

std::pair<NetModelTest::handles, NetModelTest::answer>
NetModelTest::with_connection(const NetModelTest::handles &h,
                              const std::optional<std::shared_ptr<int>> &o) {
  if (o.has_value()) {
    const std::shared_ptr<int> &c = *o;
    return std::make_pair(
        handles{h.ls, h.cs.app(List::list<std::shared_ptr<int>>::cons(
                          c, List::list<std::shared_ptr<int>>::nil()))},
        answer::did(true));
  }
  return std::make_pair(h, answer::did(false));
}

std::pair<NetModelTest::handles, NetModelTest::answer>
NetModelTest::do_op(const NetModelTest::handles &h, const NetModelTest::op &o) {
  if (std::holds_alternative<NetModelTest::op::Listen_>(o.v())) {
    int yes = 1;
    std::signal(SIGPIPE, SIG_IGN);
    addrinfo hints = addrinfo();
    hints.ai_socktype = SOCK_STREAM;
    hints.ai_flags = AI_NUMERICSERV | AI_PASSIVE;
    addrinfo *addresses = nullptr;
    int fd = -1;
    if (true &&
        ::getaddrinfo(std::string("127.0.0.1")
                          .empty() ? nullptr : std::string("127.0.0.1").c_str(),
                      std::to_string(INT64_C(0)).c_str(), &hints, &addresses) ==
        0) {
      addrinfo *address = addresses;
      while (fd < 0 && address != nullptr) {
        fd = ::socket(address->ai_family, address->ai_socktype,
                      address->ai_protocol);
        if (fd >= 0 &&
            !(::setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof(yes)) ==
              0 &&
              ::bind(fd, address->ai_addr, address->ai_addrlen) == 0 &&
              ::listen(fd, SOMAXCONN) == 0)) {
          ::close(fd);
          fd = -1;
        }
        address = address->ai_next;
      }
      ::freeaddrinfo(addresses);
    }
    std::optional<std::shared_ptr<int>> l =
        fd >= 0 ? std::optional<std::shared_ptr<int>>(
                      std::shared_ptr<int>(new int(fd), [](int *fd) {
                        ::close(*fd);
                        delete fd;
                      }))
                : std::optional<std::shared_ptr<int>>();
    return with_listener(h, l);
  } else if (std::holds_alternative<NetModelTest::op::Connect_>(o.v())) {
    const auto &[l] = std::get<NetModelTest::op::Connect_>(o.v());
    return on_listener(h, l, [=, h = h](const std::shared_ptr<int> &l0) {
      sockaddr_storage address0 = sockaddr_storage();
      socklen_t length = sizeof(address0);
      std::string port0(NI_MAXSERV, '\0');
      auto known =
          ::getsockname(*l0, reinterpret_cast<sockaddr *>(&address0),
                        &length) ==
          0 &&
          ::getnameinfo(reinterpret_cast<sockaddr *>(&address0), length,
                        nullptr, 0, port0.data(),
                        static_cast<socklen_t>(port0.size()), NI_NUMERICSERV) ==
          0;
      int64_t port = known ? std::atoi(port0.c_str()) : 0;
      std::signal(SIGPIPE, SIG_IGN);
      addrinfo hints0 = addrinfo();
      hints0.ai_socktype = SOCK_STREAM;
      hints0.ai_flags = AI_NUMERICSERV;
      addrinfo *addresses0 = nullptr;
      int fd0 = -1;
      if (port <= 65535 &&
          ::getaddrinfo(std::string("127.0.0.1")
                            .empty() ? nullptr
                                     : std::string("127.0.0.1").c_str(),
                        std::to_string(port).c_str(), &hints0, &addresses0) ==
          0) {
        addrinfo *address1 = addresses0;
        while (fd0 < 0 && address1 != nullptr) {
          fd0 = ::socket(address1->ai_family, address1->ai_socktype,
                         address1->ai_protocol);
          if (fd0 >= 0 &&
              !(::connect(fd0, address1->ai_addr, address1->ai_addrlen) == 0)) {
            ::close(fd0);
            fd0 = -1;
          }
          address1 = address1->ai_next;
        }
        ::freeaddrinfo(addresses0);
      }
      std::optional<std::shared_ptr<int>> c =
          fd0 >= 0 ? std::optional<std::shared_ptr<int>>(
                         std::shared_ptr<int>(new int(fd0), [](int *fd) {
                           ::close(*fd);
                           delete fd;
                         }))
                   : std::optional<std::shared_ptr<int>>();
      return with_connection(h, c);
    });
  } else if (std::holds_alternative<NetModelTest::op::Accept_>(o.v())) {
    const auto &[l] = std::get<NetModelTest::op::Accept_>(o.v());
    return on_listener(h, l, [=, h = h](const std::shared_ptr<int> &l0) {
      int fd1 = ::accept(*l0, nullptr, nullptr);
      while (fd1 < 0 && (errno == EINTR || errno == ECONNABORTED)) {
        fd1 = ::accept(*l0, nullptr, nullptr);
      }
      std::optional<std::shared_ptr<int>> c =
          fd1 >= 0 ? std::optional<std::shared_ptr<int>>(
                         std::shared_ptr<int>(new int(fd1), [](int *fd) {
                           ::close(*fd);
                           delete fd;
                         }))
                   : std::optional<std::shared_ptr<int>>();
      return with_connection(h, c);
    });
  } else if (std::holds_alternative<NetModelTest::op::Stop>(o.v())) {
    const auto &[l] = std::get<NetModelTest::op::Stop>(o.v());
    return on_listener(h, l, [=, h = h](const std::shared_ptr<int> &l0) {
      ::close(std::exchange(*l0, -1));
      return std::make_pair(h, answer::did(true));
    });
  } else if (std::holds_alternative<NetModelTest::op::Say>(o.v())) {
    const auto &[c, s] = std::get<NetModelTest::op::Say>(o.v());
    return on_connection(h, c, [=](const std::shared_ptr<int> &c0) {
      std::size_t sent = 0;
      ssize_t count = 0;
      while (count >= 0 && sent < s.size()) {
        count = ::send(*c0, s.data() + sent, s.size() - sent, 0);
        if (count >= 0) {
          sent = sent + static_cast<std::size_t>(count);
        } else if (errno == EINTR) {
          count = 0;
        }
      }
      bool b = sent == s.size();
      return answer::did(b);
    });
  } else if (std::holds_alternative<NetModelTest::op::Hear>(o.v())) {
    const auto &[c, n] = std::get<NetModelTest::op::Hear>(o.v());
    return on_connection(h, c, [=](const std::shared_ptr<int> &c0) {
      std::string
      bytes(static_cast<std::size_t>(std::min<int64_t>(n, INT64_C(16777211))),
            '\0');
      ssize_t count0 = bytes.empty() && *c0 >= 0
          ? 0
          : ::recv(*c0, bytes.data(), bytes.size(), 0);
      while (count0 < 0 && errno == EINTR) {
        count0 = ::recv(*c0, bytes.data(), bytes.size(), 0);
      }
      bytes.resize(static_cast<std::size_t>(std::max<ssize_t>(count0, 0)));
      std::optional<std::string> s =
          count0 >= 0 ? std::optional<std::string>(std::move(bytes))
                      : std::optional<std::string>();
      return answer::got(std::move(s));
    });
  } else if (std::holds_alternative<NetModelTest::op::HearExactly>(o.v())) {
    const auto &[c, n] = std::get<NetModelTest::op::HearExactly>(o.v());
    return on_connection(h, c, [=](const std::shared_ptr<int> &c0) {
      return answer::got(Net::receive_exactly(c0, n));
    });
  } else if (std::holds_alternative<NetModelTest::op::HearAll>(o.v())) {
    const auto &[c, limit] = std::get<NetModelTest::op::HearAll>(o.v());
    return on_connection(h, c, [=](const std::shared_ptr<int> &c0) {
      return answer::got(Net::receive_all(c0, limit));
    });
  } else if (std::holds_alternative<NetModelTest::op::Finish>(o.v())) {
    const auto &[c] = std::get<NetModelTest::op::Finish>(o.v());
    return on_connection(h, c, [](const std::shared_ptr<int> &c0) {
      ::shutdown(*c0, SHUT_WR);
      return answer::did(true);
    });
  } else if (std::holds_alternative<NetModelTest::op::Limit>(o.v())) {
    const auto &[c, ms] = std::get<NetModelTest::op::Limit>(o.v());
    return on_connection(h, c, [=](const std::shared_ptr<int> &c0) {
      timeval limit0 = timeval();
      limit0.tv_sec = ms / 1000;
      limit0.tv_usec = static_cast<suseconds_t>(ms % 1000 * 1000);
      bool b =
          ::setsockopt(*c0, SOL_SOCKET, SO_RCVTIMEO, &limit0, sizeof(limit0)) ==
          0 &&
          ::setsockopt(*c0, SOL_SOCKET, SO_SNDTIMEO, &limit0, sizeof(limit0)) ==
          0;
      return answer::did(b);
    });
  } else {
    const auto &[c] = std::get<NetModelTest::op::HangUp>(o.v());
    return on_connection(h, c, [](const std::shared_ptr<int> &c0) {
      ::close(std::exchange(*c0, -1));
      return answer::did(true);
    });
  }
}

std::optional<uint64_t> NetModelTest::replay_from(
    const List::list<std::pair<NetModelTest::op, NetModelTest::answer>> &l,
    const NetModelTest::handles &h, uint64_t n) {
  NetModelTest::handles cur_h = h;
  const List::list<std::pair<NetModelTest::op, NetModelTest::answer>> *cur_l =
      &l;
  while (const auto *c = std::get_if<List::list<
             std::pair<NetModelTest::op, NetModelTest::answer>>::Cons>(
             &cur_l->v())) {
    const auto &[p, l0] = *c;
    const auto &[o, a] = p;
    auto [h0, b] = do_op(cur_h, o);
    if (a.same(std::move(b))) {
      ++n;
      cur_h = std::move(h0);
      cur_l = l0.get();
    } else {
      return std::make_optional<uint64_t>(n);
    }
  }
  return std::optional<uint64_t>();
}

std::optional<uint64_t> NetModelTest::replay(uint64_t i) {
  return replay_from(
      ListDef::nth<
          List::list<std::pair<NetModelTest::op, NetModelTest::answer>>>(
          i, scripts,
          List::list<std::pair<NetModelTest::op, NetModelTest::answer>>::nil()),
      none, 0);
}

std::optional<std::string>
NetModelTest::ask(const std::string &host, int64_t port,
                  const std::string &request) {
  std::signal(SIGPIPE, SIG_IGN);
  addrinfo hints = addrinfo();
  hints.ai_socktype = SOCK_STREAM;
  hints.ai_flags = AI_NUMERICSERV;
  addrinfo *addresses = nullptr;
  int fd = -1;
  if (port <= 65535 &&
      ::getaddrinfo(host.empty() ? nullptr : host.c_str(),
                    std::to_string(port).c_str(), &hints, &addresses) ==
      0) {
    addrinfo *address = addresses;
    while (fd < 0 && address != nullptr) {
      fd = ::socket(address->ai_family, address->ai_socktype,
                    address->ai_protocol);
      if (fd >= 0 &&
          !(::connect(fd, address->ai_addr, address->ai_addrlen) == 0)) {
        ::close(fd);
        fd = -1;
      }
      address = address->ai_next;
    }
    ::freeaddrinfo(addresses);
  }
  std::optional<std::shared_ptr<int>> connected =
      fd >= 0 ? std::optional<std::shared_ptr<int>>(
                    std::shared_ptr<int>(new int(fd), [](int *fd) {
                      ::close(*fd);
                      delete fd;
                    }))
              : std::optional<std::shared_ptr<int>>();
  if (connected.has_value()) {
    const std::shared_ptr<int> &c = *connected;
    std::size_t sent = 0;
    ssize_t count = 0;
    while (count >= 0 && sent < request.size()) {
      count = ::send(*c, request.data() + sent, request.size() - sent, 0);
      if (count >= 0) {
        sent = sent + static_cast<std::size_t>(count);
      } else if (errno == EINTR) {
        count = 0;
      }
    }
    bool _x = sent == request.size();
    ::shutdown(*c, SHUT_WR);
    return Net::receive_all(c, INT64_C(1000000));
  }
  return std::optional<std::string>();
}

std::optional<uint64_t> Scripts::replay(uint64_t i) {
  return NetModelTest::replay(i);
}

std::optional<std::string> Scripts::ask(const std::string &host, int64_t port,
                                        const std::string &request) {
  return NetModelTest::ask(host, port, request);
}

bool Bool::eqb(bool b1, bool b2) {
  if (b1) {
    return b2;
  }
  return !b2;
}

Sum<std::string, std::optional<std::string>>
Net::receive_more(const std::shared_ptr<int> &c, int64_t n,
                  const std::string &sofar) {
  if (n <= static_cast<int64_t>(std::string_view{sofar}.size())) {
    return Sum<std::string, std::optional<std::string>>::inr(
        std::make_optional<std::string>(sofar));
  }
  std::string bytes(
      static_cast<std::size_t>(
          std::min<int64_t>(
              static_cast<int64_t>(
                  (static_cast<uint64_t>(n) -
                   static_cast<uint64_t>(
                       static_cast<int64_t>(std::string_view{sofar}.size()))) &
                  UINT64_C(9223372036854775807)),
              INT64_C(16777211))),
      '\0');
  ssize_t count =
      bytes.empty() && *c >= 0 ? 0 : ::recv(*c, bytes.data(), bytes.size(), 0);
  while (count < 0 && errno == EINTR) {
    count = ::recv(*c, bytes.data(), bytes.size(), 0);
  }
  bytes.resize(static_cast<std::size_t>(std::max<ssize_t>(count, 0)));
  std::optional<std::string> received =
      count >= 0 ? std::optional<std::string>(std::move(bytes))
                 : std::optional<std::string>();
  if (received.has_value()) {
    const std::string &more = *received;
    return static_cast<int64_t>(std::string_view{more}.size()) ==
           INT64_C(0)
        ? Sum<std::string, std::optional<std::string>>::inr(
              std::optional<std::string>())
        : Sum<std::string, std::optional<std::string>>::inl(
              (sofar + more).substr(0, 16777211));
  }
  return Sum<std::string, std::optional<std::string>>::inr(
      std::optional<std::string>());
}

std::optional<std::string> Net::receive_exactly(const std::shared_ptr<int> &c,
                                                int64_t n) {
  if (n <= INT64_C(16777211)) {
    return itree_iter(
        [=](const std::string &sofar) { return receive_more(c, n, sofar); },
        std::string(""));
  }
  return std::optional<std::string>();
}

Sum<std::string, std::optional<std::string>>
Net::receive_rest(const std::shared_ptr<int> &c, int64_t limit,
                  const std::string &sofar) {
  std::string bytes(
      static_cast<std::size_t>(
          std::min<int64_t>(INT64_C(65536), INT64_C(16777211))),
      '\0');
  ssize_t count =
      bytes.empty() && *c >= 0 ? 0 : ::recv(*c, bytes.data(), bytes.size(), 0);
  while (count < 0 && errno == EINTR) {
    count = ::recv(*c, bytes.data(), bytes.size(), 0);
  }
  bytes.resize(static_cast<std::size_t>(std::max<ssize_t>(count, 0)));
  std::optional<std::string> received =
      count >= 0 ? std::optional<std::string>(std::move(bytes))
                 : std::optional<std::string>();
  if (received.has_value()) {
    const std::string &more = *received;
    if (static_cast<int64_t>(std::string_view{more}.size()) == INT64_C(0)) {
      return Sum<std::string, std::optional<std::string>>::inr(
          std::make_optional<std::string>(sofar));
    }
    return static_cast<int64_t>(std::string_view{more}.size()) <=
           static_cast<int64_t>(
               (static_cast<uint64_t>(limit) -
                static_cast<uint64_t>(
                    static_cast<int64_t>(std::string_view{sofar}.size()))) &
               UINT64_C(9223372036854775807))
        ? Sum<std::string, std::optional<std::string>>::inl(
              (sofar + more).substr(0, 16777211))
        : Sum<std::string, std::optional<std::string>>::inr(
              std::optional<std::string>());
  }
  return Sum<std::string, std::optional<std::string>>::inr(
      std::optional<std::string>());
}

std::optional<std::string> Net::receive_all(const std::shared_ptr<int> &c,
                                            int64_t limit) {
  int64_t limit0;
  if (limit <= INT64_C(16777211)) {
    limit0 = limit;
  } else {
    limit0 = INT64_C(16777211);
  }
  return itree_iter(
      [=](const std::string &sofar) { return receive_rest(c, limit0, sofar); },
      std::string(""));
}
