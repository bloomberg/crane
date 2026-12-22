#include "net.h"

std::optional<std::shared_ptr<int>> NetTest::connecting(const std::string &host,
                                                        int64_t port) {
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
  return fd >= 0 ? std::optional<std::shared_ptr<int>>(
                       std::shared_ptr<int>(new int(fd), [](int *fd) {
                         ::close(*fd);
                         delete fd;
                       }))
                 : std::optional<std::shared_ptr<int>>();
}

std::optional<std::shared_ptr<int>> NetTest::listening(const std::string &host,
                                                       int64_t port) {
  int yes = 1;
  std::signal(SIGPIPE, SIG_IGN);
  addrinfo hints = addrinfo();
  hints.ai_socktype = SOCK_STREAM;
  hints.ai_flags = AI_NUMERICSERV | AI_PASSIVE;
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
  return fd >= 0 ? std::optional<std::shared_ptr<int>>(
                       std::shared_ptr<int>(new int(fd), [](int *fd) {
                         ::close(*fd);
                         delete fd;
                       }))
                 : std::optional<std::shared_ptr<int>>();
}

int64_t NetTest::port_of(const std::shared_ptr<int> &l) {
  sockaddr_storage address = sockaddr_storage();
  socklen_t length = sizeof(address);
  std::string port(NI_MAXSERV, '\0');
  auto known =
      ::getsockname(*l, reinterpret_cast<sockaddr *>(&address), &length) == 0 &&
      ::getnameinfo(reinterpret_cast<sockaddr *>(&address), length, nullptr, 0,
                    port.data(), static_cast<socklen_t>(port.size()),
                    NI_NUMERICSERV) ==
      0;
  return known ? std::atoi(port.c_str()) : 0;
}

std::optional<std::shared_ptr<int>>
NetTest::accepting(const std::shared_ptr<int> &l) {
  int fd = ::accept(*l, nullptr, nullptr);
  while (fd < 0 && (errno == EINTR || errno == ECONNABORTED)) {
    fd = ::accept(*l, nullptr, nullptr);
  }
  return fd >= 0 ? std::optional<std::shared_ptr<int>>(
                       std::shared_ptr<int>(new int(fd), [](int *fd) {
                         ::close(*fd);
                         delete fd;
                       }))
                 : std::optional<std::shared_ptr<int>>();
}

void NetTest::stop(const std::shared_ptr<int> &l) {
  ::close(std::exchange(*l, -1));
}

bool NetTest::say(const std::shared_ptr<int> &c, const std::string &s) {
  std::size_t sent = 0;
  ssize_t count = 0;
  while (count >= 0 && sent < s.size()) {
    count = ::send(*c, s.data() + sent, s.size() - sent, 0);
    if (count >= 0) {
      sent = sent + static_cast<std::size_t>(count);
    } else if (errno == EINTR) {
      count = 0;
    }
  }
  return sent == s.size();
}

std::optional<std::string> NetTest::hear(const std::shared_ptr<int> &c,
                                         int64_t n) {
  std::string
  bytes(static_cast<std::size_t>(std::min<int64_t>(n, INT64_C(16777211))),
        '\0');
  ssize_t count =
      bytes.empty() && *c >= 0 ? 0 : ::recv(*c, bytes.data(), bytes.size(), 0);
  while (count < 0 && errno == EINTR) {
    count = ::recv(*c, bytes.data(), bytes.size(), 0);
  }
  bytes.resize(static_cast<std::size_t>(std::max<ssize_t>(count, 0)));
  return count >= 0 ? std::optional<std::string>(std::move(bytes))
                    : std::optional<std::string>();
}

void NetTest::finish(const std::shared_ptr<int> &c) { ::shutdown(*c, SHUT_WR); }

bool NetTest::patience(const std::shared_ptr<int> &c, int64_t ms) {
  timeval limit = timeval();
  limit.tv_sec = ms / 1000;
  limit.tv_usec = static_cast<suseconds_t>(ms % 1000 * 1000);
  return ::setsockopt(*c, SOL_SOCKET, SO_RCVTIMEO, &limit, sizeof(limit)) ==
         0 &&
         ::setsockopt(*c, SOL_SOCKET, SO_SNDTIMEO, &limit, sizeof(limit)) == 0;
}

void NetTest::hang_up(const std::shared_ptr<int> &c) {
  ::close(std::exchange(*c, -1));
}

std::optional<std::string> NetTest::hear_exactly(const std::shared_ptr<int> &c,
                                                 int64_t n) {
  return Net::receive_exactly(c, n);
}

std::optional<std::string> NetTest::hear_all(const std::shared_ptr<int> &c,
                                             int64_t limit) {
  return Net::receive_all(c, limit);
}

bool NetTest::echo(const std::shared_ptr<int> &c) {
  auto f = [=](std::monostate) {
    std::string bytes(
        static_cast<std::size_t>(
            std::min<int64_t>(INT64_C(4096), INT64_C(16777211))),
        '\0');
    ssize_t count =
        bytes.empty() && *c >= 0 ? 0
                                 : ::recv(*c, bytes.data(), bytes.size(), 0);
    while (count < 0 && errno == EINTR) {
      count = ::recv(*c, bytes.data(), bytes.size(), 0);
    }
    bytes.resize(static_cast<std::size_t>(std::max<ssize_t>(count, 0)));
    std::optional<std::string> received =
        count >= 0 ? std::optional<std::string>(std::move(bytes))
                   : std::optional<std::string>();
    if (received.has_value()) {
      const std::string &s = *received;
      if (static_cast<int64_t>(std::string_view{s}.size()) == INT64_C(0)) {
        ::shutdown(*c, SHUT_WR);
        return Sum<std::monostate, bool>::inr(true);
      }
      std::size_t sent0 = 0;
      ssize_t count0 = 0;
      while (count0 >= 0 && sent0 < s.size()) {
        count0 = ::send(*c, s.data() + sent0, s.size() - sent0, 0);
        if (count0 >= 0) {
          sent0 = sent0 + static_cast<std::size_t>(count0);
        } else if (errno == EINTR) {
          count0 = 0;
        }
      }
      bool sent = sent0 == s.size();
      return sent ? Sum<std::monostate, bool>::inl(std::monostate{})
                  : Sum<std::monostate, bool>::inr(false);
    }
    return Sum<std::monostate, bool>::inr(false);
  };
  auto tt1 = std::monostate{};
  return itree_iter(std::move(f), std::move(tt1));
}

uint64_t NetTest::serve(uint64_t n, const std::shared_ptr<int> &l,
                        uint64_t served) {
  while (n != 0) {
    int fd = ::accept(*l, nullptr, nullptr);
    while (fd < 0 && (errno == EINTR || errno == ECONNABORTED)) {
      fd = ::accept(*l, nullptr, nullptr);
    }
    std::optional<std::shared_ptr<int>> accepted =
        fd >= 0 ? std::optional<std::shared_ptr<int>>(
                      std::shared_ptr<int>(new int(fd), [](int *fd) {
                        ::close(*fd);
                        delete fd;
                      }))
                : std::optional<std::shared_ptr<int>>();
    if (accepted.has_value()) {
      const std::shared_ptr<int> &c = *accepted;
      bool echoed = echo(c);
      ::close(std::exchange(*c, -1));
      served = echoed ? served + 1 : served;
      --n;
    } else {
      return served;
    }
  }
  return served;
}

std::optional<std::string> NetTest::ask(const std::string &host, int64_t port,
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
