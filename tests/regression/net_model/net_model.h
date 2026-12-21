#pragma once
/// @file
/// The model of a network (`Monads.NetModel`) against the C++ that performs the
/// same operations: scripts of pseudo-random operations, whose answers the
/// model computes here, are run again on real sockets by the extracted program,
/// which compares what each answers. And programs proved correct in the model.

#include <algorithm>
#include <atomic>
#include <cerrno>
#include <crane_itree.h>
#include <csignal>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <initializer_list>
#include <memory>
#include <netdb.h>
#include <netinet/in.h>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/types.h>
#include <unistd.h>
#include <utility>
#include <variant>

struct Bool {
  static bool eqb(bool b1, bool b2);
};

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`.
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    A a0;
  };

  struct Inr {
    B a0;
  };

  using variant_t = std::variant<Inl, Inr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum() {}

  explicit Sum(Inl _v) : v_(std::move(_v)) {}

  explicit Sum(Inr _v) : v_(std::move(_v)) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct List {
  /// Polymorphic lists and some operations.
  template <typename A> struct list {
    // TYPES
    struct Nil {};

    struct Cons {
      A a;
      std::shared_ptr<typename List::template list<A>> l;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    list() {}

    explicit list(Nil _v) : v_(_v) {}

    explicit list(Cons _v) : v_(std::move(_v)) {}

    static typename List::template list<A> nil() {
      return typename List::template list<A>(Nil{});
    }

    static typename List::template list<A>
    cons(A a, crane::shared_child_slot<typename List::template list<A>> l) {
      return typename List::template list<A>(Cons{std::move(a), l.take()});
    }

    static typename List::template list<A> of(std::initializer_list<A> xs) {
      typename List::template list<A> l = List::template list<A>::nil();
      for (auto &x : std::views::reverse(xs)) {
        l = List::template list<A>::cons(x, std::move(l));
      }
      return l;
    }

    // MANIPULATORS
    ~list() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v)
          -> std::shared_ptr<typename List::template list<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->l);
          }
        }
        return nullptr;
      };
      std::shared_ptr<typename List::template list<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    list(const list &) = default;
    list &operator=(const list &) = default;
    list(list &&) = default;
    list &operator=(list &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t length() const {
      std::size_t _pending = 0;
      const typename List::template list<A> *cur = this;
      while (const auto *c = std::get_if<Cons>(&cur->v())) {
        const auto &[_, l_] = *c;
        ++_pending;
        cur = l_.get();
      }
      return _pending;
    }

    /// Concatenation of two lists.
    typename List::template list<A>
    app(typename List::template list<A> m) const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<typename List::template list<A>> _root{};
      std::shared_ptr<typename List::template list<A>> *_write = nullptr;
      const typename List::template list<A> *cur = this;
      while (const auto *c = std::get_if<Cons>(&cur->v())) {
        const auto &[a, l1] = *c;
        auto _cell = Cons(a, nullptr);
        typename List::template list<A> &_node = _write
            ? *(*_write = std::make_shared<typename List::template list<A>>(
                    std::move(_cell)))
            : _root.emplace(std::move(_cell));
        _write = &std::get<Cons>(_node.v_mut()).l;
        cur = l1.get();
      }
      auto _value = std::move(m);
      (_write ? *(*_write = std::make_shared<typename List::template list<A>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }
  };

  template <typename A>
  static std::optional<A> nth_error(const List::list<A> &l, uint64_t n);
};

enum class Comparison { EQ, LT, GT };

struct ListDef {
  template <typename A>
  static A nth(uint64_t n, const List::list<A> &l, A default_);
};

struct NetDefs {
  /// One step of `receive_exactly`, after receiving @p sofar.
  static Sum<std::string, std::optional<std::string>>
  receive_more(const std::shared_ptr<int> &c, int64_t n,
               const std::string &sofar);
  /// The next @p n bytes, all of them. `None` if the other side finishes or
  /// fails before, or @p n is more than `PrimString.max_length` (16777211); the
  /// bytes that did come are then lost.
  static std::optional<std::string>
  receive_exactly(const std::shared_ptr<int> &c, int64_t n);
  /// One step of `receive_all`, after receiving @p sofar.
  static Sum<std::string, std::optional<std::string>>
  receive_rest(const std::shared_ptr<int> &c, int64_t limit,
               const std::string &sofar);
  /// All the bytes until the other side finishes sending. `None` if it fails
  /// before, or sends more than @p limit or `PrimString.max_length` (16777211).
  static std::optional<std::string> receive_all(const std::shared_ptr<int> &c,
                                                int64_t limit);
};

struct NetModelTest {
  /// What an operation answers.
  struct answer {
    // TYPES
    struct Did {
      bool b;
    };

    struct Got {
      std::optional<std::string> s;
    };

    using variant_t = std::variant<Did, Got>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    answer() {}

    explicit answer(Did _v) : v_(std::move(_v)) {}

    explicit answer(Got _v) : v_(std::move(_v)) {}

    static answer did(bool b) { return answer(Did{b}); }

    static answer got(std::optional<std::string> s) {
      return answer(Got{std::move(s)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    bool same(const answer &b) const {
      if (std::holds_alternative<Did>(this->v())) {
        const auto &[x] = std::get<Did>(this->v());
        if (std::holds_alternative<Got>(b.v())) {
          return false;
        } else {
          const auto &[y] = std::get<Did>(b.v());
          return Bool::eqb(x, y);
        }
      } else {
        const auto &[s] = std::get<Got>(this->v());
        if (s.has_value()) {
          const std::string &x = *s;
          if (std::holds_alternative<Did>(b.v())) {
            return false;
          } else {
            const auto &[s0] = std::get<Got>(b.v());
            if (s0.has_value()) {
              const std::string &y = *s0;
              switch (static_cast<Comparison>(
                          ((std::string_view{x}) < (std::string_view{y})) +
                          2 *
                          ((std::string_view{x}) > (std::string_view{y})))) {
              case Comparison::EQ: {
                return true;
              }
              default: {
                return false;
              }
              }
            } else {
              return false;
            }
          }
        } else {
          if (std::holds_alternative<Did>(b.v())) {
            return false;
          } else {
            const auto &[s0] = std::get<Got>(b.v());
            return !s0.has_value();
          }
        }
      }
    }
  };

  /// Operations on the listeners and connections had so far, by number.
  struct op {
    // TYPES
    struct Listen_ {};

    struct Connect_ {
      uint64_t l;
    };

    struct Accept_ {
      uint64_t l;
    };

    struct Stop {
      uint64_t l;
    };

    struct Say {
      uint64_t c;
      std::string s;
    };

    struct Hear {
      uint64_t c;
      int64_t n;
    };

    struct HearExactly {
      uint64_t c;
      int64_t n;
    };

    struct HearAll {
      uint64_t c;
      int64_t limit;
    };

    struct Finish {
      uint64_t c;
    };

    struct Limit {
      uint64_t c;
      int64_t ms;
    };

    struct HangUp {
      uint64_t c;
    };

    using variant_t = std::variant<Listen_, Connect_, Accept_, Stop, Say, Hear,
                                   HearExactly, HearAll, Finish, Limit, HangUp>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    op() {}

    explicit op(Listen_ _v) : v_(_v) {}

    explicit op(Connect_ _v) : v_(std::move(_v)) {}

    explicit op(Accept_ _v) : v_(std::move(_v)) {}

    explicit op(Stop _v) : v_(std::move(_v)) {}

    explicit op(Say _v) : v_(std::move(_v)) {}

    explicit op(Hear _v) : v_(std::move(_v)) {}

    explicit op(HearExactly _v) : v_(std::move(_v)) {}

    explicit op(HearAll _v) : v_(std::move(_v)) {}

    explicit op(Finish _v) : v_(std::move(_v)) {}

    explicit op(Limit _v) : v_(std::move(_v)) {}

    explicit op(HangUp _v) : v_(std::move(_v)) {}

    static op listen_() { return op(Listen_{}); }

    static op connect_(uint64_t l) { return op(Connect_{l}); }

    static op accept_(uint64_t l) { return op(Accept_{l}); }

    static op stop(uint64_t l) { return op(Stop{l}); }

    static op say(uint64_t c, std::string s) {
      return op(Say{c, std::move(s)});
    }

    static op hear(uint64_t c, int64_t n) { return op(Hear{c, n}); }

    static op hearexactly(uint64_t c, int64_t n) {
      return op(HearExactly{c, n});
    }

    static op hearall(uint64_t c, int64_t limit) {
      return op(HearAll{c, limit});
    }

    static op finish(uint64_t c) { return op(Finish{c}); }

    static op limit(uint64_t c, int64_t ms) { return op(Limit{c, ms}); }

    static op hangup(uint64_t c) { return op(HangUp{c}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct handles {
    List::list<std::shared_ptr<int>> ls;
    List::list<std::shared_ptr<int>> cs;
  };

  [[gnu::used]] static inline const handles none =
      handles{List::list<std::shared_ptr<int>>::nil(),
              List::list<std::shared_ptr<int>>::nil()};
  static std::pair<handles, answer>
  with_listener(const handles &h, const std::optional<std::shared_ptr<int>> &o);
  static std::pair<handles, answer>
  with_connection(const handles &h,
                  const std::optional<std::shared_ptr<int>> &o);

  template <typename F>
  static std::pair<handles, answer> on_listener(const handles &h, uint64_t l,
                                                F &&f) {
    auto _cs = List::nth_error<std::shared_ptr<int>>(h.ls, l);
    return _cs.has_value() ? f(*_cs) : std::make_pair(h, answer::did(false));
  }

  template <typename F>
  static std::pair<handles, answer> on_connection(const handles &h, uint64_t c,
                                                  F &&f) {
    auto _cs = List::nth_error<std::shared_ptr<int>>(h.cs, c);
    return _cs.has_value() ? std::make_pair(h, f(*_cs))
                           : std::make_pair(h, answer::did(false));
  }

  static std::pair<handles, answer> do_op(const handles &h, const op &o);
  [[gnu::used]] static inline const List::list<
      List::list<std::pair<op, answer>>> scripts = List::list<
      List::list<std::pair<op, answer>>>::of({
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     0,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(true)),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(0, "bcd"), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(0)), answer::did(true)),
          std::make_pair(op::say(1, "efghij"), answer::did(true)),
          std::make_pair(op::say(0, "bcd"), answer::did(false)),
          std::make_pair(op::stop(0), answer::did(true)), std::make_pair(
                                                              op::hearexactly(
                                                                  0,
                                                                  INT64_C(4)),
                                                              answer::got(std::make_optional<
                                                                  std::string>(
                                                                  std::string(
                                                                      "efgh")))),
          std::make_pair(
              op::hearexactly(0, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("i")))),
          std::make_pair(op::stop(0), answer::did(true)), std::make_pair(
                                                              op::hearexactly(
                                                                  0,
                                                                  INT64_C(1)),
                                                              answer::got(
                                                                  std::make_optional<
                                                                      std::string>(
                                                                      std::string(
                                                                          "j")))),
          std::make_pair(op::listen_(), answer::did(true)), std::make_pair(
                                                                op::hearall(
                                                                    1,
                                                                    INT64_C(
                                                                        5000)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "bcd")))),
          std::make_pair(op::say(1, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        0,
                                                                        INT64_C(
                                                                            2)),
                                                                    answer::got(std::make_optional<std::string>(std::string("bc")))),
          std::make_pair(op::finish(1), answer::did(true)), std::make_pair(
                                                                op::hearall(
                                                                    0,
                                                                    INT64_C(
                                                                        5000)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "d")))),
          std::make_pair(op::say(1, "bcd"), answer::did(false)),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::hangup(1), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::say(1, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hearexactly(1, INT64_C(2)),
                                                                     answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hearexactly(
                                                                      0,
                                                                      INT64_C(3)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearall(0, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearall(1, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::say(
                                                                      1,
                                                                      "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                  answer::did(
                                                                      false)),
          std::make_pair(op::connect_(1), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::limit(1, INT64_C(0)), answer::did(false)),
          std::make_pair(op::say(1, "bcd"), answer::did(false)),
          std::make_pair(op::say(1, "bcd"), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hear(
                                                                      0,
                                                                      INT64_C(4)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, "bcd"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(1, "a"), answer::did(false)),
          std::make_pair(op::say(1, "efghij"), answer::did(false)),
          std::make_pair(op::hear(1, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hear(0, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hear(0, INT64_C(4)),
                                                                     answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(2, "efghij"), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    0,
                                                                    INT64_C(3)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(
              op::hearall(0, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearall(0, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(1, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearall(0, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(1), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     0,
                                                                     INT64_C(1)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::say(3, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hear(
                                                                        0,
                                                                        INT64_C(
                                                                            0)),
                                                                    answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(1, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hearexactly(
                                                                      1,
                                                                      INT64_C(3)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::say(3, ""), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     0,
                                                                     INT64_C(3)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(0), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    3,
                                                                    INT64_C(1)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "e")))),
          std::make_pair(op::hearexactly(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(1, "efghij"), answer::did(false)),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::hear(1, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearall(1, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::hearexactly(1, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(2, ""), answer::did(true)),
          std::make_pair(
              op::hearexactly(2, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("bc")))),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(2, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("d")))),
          std::make_pair(op::hangup(1), answer::did(true)),
          std::make_pair(op::finish(1), answer::did(true)),
          std::make_pair(op::say(3, "a"), answer::did(true)),
          std::make_pair(
              op::hearall(0, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string(""))))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(0, "a"), answer::did(true)),
          std::make_pair(op::limit(1, INT64_C(0)), answer::did(true)),
          std::make_pair(op::hangup(0), answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(false)),
          std::make_pair(op::finish(0), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    1,
                                                                    INT64_C(3)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "a")))),
          std::make_pair(
              op::say(
                  0,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::hear(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearall(1, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, "a"), answer::did(false)), std::make_pair(
                                                                   op::hearexactly(
                                                                       0,
                                                                       INT64_C(
                                                                           4)),
                                                                   answer::got(
                                                                       std::optional<
                                                                           std::string>())),
          std::make_pair(op::say(0, "bcd"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     0,
                                                                     INT64_C(2)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::say(
                                                                      2,
                                                                      "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                  answer::did(
                                                                      true)),
          std::make_pair(op::limit(2, INT64_C(0)), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     5,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::finish(3), answer::did(true)),
          std::make_pair(op::say(2, "efghij"), answer::did(true)),
          std::make_pair(op::hangup(4), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    1,
                                                                    INT64_C(4)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::hearexactly(2, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(3, "efghij"), answer::did(false)),
          std::make_pair(
              op::hearall(1, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearall(5, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(3, "bcd"), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     4,
                                                                     INT64_C(2)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::hearexactly(5, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(3, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(7, "bcd"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::hangup(6), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    8,
                                                                    INT64_C(0)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::finish(6), answer::did(true)),
          std::make_pair(op::limit(9, INT64_C(30)), answer::did(true)),
          std::make_pair(
              op::hear(9, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::say(
                  8,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::finish(5), answer::did(true)),
          std::make_pair(op::limit(8, INT64_C(30)), answer::did(true)),
          std::make_pair(
              op::hearexactly(6, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::hangup(8), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     7,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(12, "a"), answer::did(true)),
          std::make_pair(op::say(12, "a"), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(9, ""), answer::did(true)),
          std::make_pair(op::stop(0), answer::did(true)), std::make_pair(
                                                              op::say(
                                                                  11,
                                                                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                              answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::say(10, ""), answer::did(true)),
          std::make_pair(
              op::hear(12, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(
              op::hearexactly(10, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("zzzz")))),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(
              op::hearexactly(10, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(12, "efghij"), answer::did(true)),
          std::make_pair(op::say(13, "bcd"), answer::did(true)),
          std::make_pair(
              op::hear(10, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("z")))),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(10, "bcd"), answer::did(true)),
          std::make_pair(
              op::hearexactly(10, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("zzzz")))),
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::hangup(9), answer::did(true)),
          std::make_pair(
              op::hearexactly(11, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::limit(13, INT64_C(30)), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::hearall(9, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(10, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("zzz"))))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    0,
                                                                    INT64_C(0)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(
              op::hearexactly(1, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hangup(1), answer::did(true)),
          std::make_pair(op::finish(1), answer::did(true)),
          std::make_pair(op::say(1, "bcd"), answer::did(false)),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::say(0, "a"), answer::did(false)), std::make_pair(
                                                                   op::say(
                                                                       1,
                                                                       "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                   answer::did(
                                                                       false)),
          std::make_pair(op::hearall(1, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hear(1, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hear(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hear(1, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(1, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::say(
                  0,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearall(0, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(1, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hearexactly(0, INT64_C(1)),
                                                                     answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(1, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::finish(1), answer::did(true)), std::make_pair(
                                                                op::say(
                                                                    0,
                                                                    "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                answer::did(
                                                                    false)),
          std::make_pair(op::say(0, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::say(
                                                                         0,
                                                                         "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                     answer::did(
                                                                         false)),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::limit(1, INT64_C(30)), answer::did(false)),
          std::make_pair(op::hear(1, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     0,
                                                                     INT64_C(3)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::limit(2, INT64_C(30)), answer::did(true)),
          std::make_pair(op::finish(1), answer::did(true)),
          std::make_pair(op::say(1, ""), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    2,
                                                                    INT64_C(2)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::hear(1, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::finish(1), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    0,
                                                                    INT64_C(4)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::hearexactly(0, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(3, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hear(
                                                                        1,
                                                                        INT64_C(
                                                                            4)),
                                                                    answer::got(
                                                                        std::optional<
                                                                            std::string>())),
          std::make_pair(
              op::say(
                  2,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::hearexactly(0, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hangup(2), answer::did(true)), std::make_pair(
                                                                op::hearall(
                                                                    0,
                                                                    INT64_C(
                                                                        5000)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::hearall(1, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearall(0, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hear(0, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::limit(1, INT64_C(30)), answer::did(false)),
          std::make_pair(op::say(2, "efghij"), answer::did(false)),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearall(2, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearall(0, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(1, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::limit(1, INT64_C(30)), answer::did(false)),
          std::make_pair(
              op::hear(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hear(0, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hear(0, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(0, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(1), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(2, ""), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::hearexactly(2, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     0,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(1, "a"), answer::did(true)),
          std::make_pair(op::finish(1), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    0,
                                                                    INT64_C(1)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "a")))),
          std::make_pair(op::finish(0), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    0,
                                                                    INT64_C(1)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(1, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hear(1, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, ""), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     1,
                                                                     INT64_C(2)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, "bcd"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::limit(2, INT64_C(0)), answer::did(true)),
          std::make_pair(
              op::say(
                  0,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::say(
                                                                     6,
                                                                     "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                 answer::did(
                                                                     true)),
          std::make_pair(op::say(6, ""), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::say(
                                                                      6,
                                                                      "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                  answer::did(
                                                                      true)),
          std::make_pair(op::hangup(6), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    6,
                                                                    INT64_C(4)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::say(4, ""), answer::did(true)),
          std::make_pair(op::finish(8), answer::did(true)),
          std::make_pair(op::say(7, "efghij"), answer::did(true)),
          std::make_pair(op::say(8, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hearall(6, INT64_C(4)),
                                                                     answer::got(std::optional<std::string>())),
          std::make_pair(op::hearall(6, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(7, ""), answer::did(true)), std::make_pair(
                                                                 op::hearall(
                                                                     5,
                                                                     INT64_C(4)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::say(5, "bcd"), answer::did(true)),
          std::make_pair(op::finish(5), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(6, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hearexactly(7, INT64_C(2)),
                                                                     answer::got(std::make_optional<std::string>(std::string("bc")))),
          std::make_pair(op::limit(6, INT64_C(0)), answer::did(false)),
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::say(4, ""), answer::did(true)),
          std::make_pair(op::say(5, "a"), answer::did(false)), std::make_pair(
                                                                   op::hearexactly(
                                                                       8,
                                                                       INT64_C(
                                                                           0)),
                                                                   answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hearexactly(
                                                                      6,
                                                                      INT64_C(2)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::limit(5, INT64_C(30)), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hearexactly(
                                                                      6,
                                                                      INT64_C(0)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::finish(4), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    8,
                                                                    INT64_C(4)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(
              op::say(
                  4,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::hearexactly(7, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::limit(4, INT64_C(30)), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hearexactly(
                                                                      4,
                                                                      INT64_C(0)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(1), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(8, ""), answer::did(true)), std::make_pair(
                                                                 op::hearall(
                                                                     7,
                                                                     INT64_C(4)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(false)), std::make_pair(
                                                                   op::hear(
                                                                       6,
                                                                       INT64_C(
                                                                           0)),
                                                                   answer::got(
                                                                       std::optional<
                                                                           std::string>())),
          std::make_pair(op::connect_(0), answer::did(false)), std::make_pair(
                                                                   op::hearexactly(
                                                                       6,
                                                                       INT64_C(
                                                                           4)),
                                                                   answer::got(
                                                                       std::optional<
                                                                           std::string>())),
          std::make_pair(op::say(7, ""), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::accept_(1), answer::did(true)),
          std::make_pair(op::say(10, "bcd"), answer::did(true)),
          std::make_pair(
              op::hear(9, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("b")))),
          std::make_pair(op::hearexactly(6, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::say(7, "efghij"), answer::did(true)),
          std::make_pair(
              op::hear(7, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::connect_(1), answer::did(true)),
          std::make_pair(
              op::hearexactly(10, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearexactly(8, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(8, "bcd"), answer::did(false)),
          std::make_pair(op::finish(10), answer::did(true)),
          std::make_pair(op::say(7, "bcd"), answer::did(true)),
          std::make_pair(op::say(9, "bcd"), answer::did(true)),
          std::make_pair(op::hearexactly(7, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hear(11, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::limit(11, INT64_C(30)), answer::did(true)),
          std::make_pair(
              op::hearexactly(10, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("bcd"))))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::hangup(1), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    1,
                                                                    INT64_C(3)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hangup(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(2, ""), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::say(
                                                                      3,
                                                                      "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                  answer::did(
                                                                      true)),
          std::make_pair(
              op::hear(4, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(1, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(1, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(4, "a"), answer::did(true)), std::make_pair(
                                                                  op::hear(
                                                                      0,
                                                                      INT64_C(3)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearall(
                                                                      1,
                                                                      INT64_C(
                                                                          5000)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     2,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(5), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    6,
                                                                    INT64_C(0)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     7,
                                                                     INT64_C(2)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::limit(6, INT64_C(30)), answer::did(true)),
          std::make_pair(op::say(7, ""), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     5,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearall(7, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::limit(5, INT64_C(30)), answer::did(true)),
          std::make_pair(op::say(9, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::say(
                                                                        7,
                                                                        "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                    answer::did(
                                                                        true)),
          std::make_pair(op::hearexactly(7, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(8, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(6, ""), answer::did(true)), std::make_pair(
                                                                 op::say(
                                                                     9,
                                                                     "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                 answer::did(
                                                                     true)),
          std::make_pair(op::finish(9), answer::did(true)),
          std::make_pair(op::say(6, "efghij"), answer::did(true)),
          std::make_pair(
              op::say(
                  7,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(
              op::say(
                  6,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(10, "efghij"), answer::did(true)),
          std::make_pair(
              op::hear(7, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearexactly(8, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("bcd")))),
          std::make_pair(op::finish(8), answer::did(true)),
          std::make_pair(op::stop(0), answer::did(true)), std::make_pair(
                                                              op::say(
                                                                  9,
                                                                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                              answer::did(false)),
          std::make_pair(op::say(7, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        11,
                                                                        INT64_C(
                                                                            3)),
                                                                    answer::got(std::make_optional<std::string>(std::string("efg")))),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::finish(11), answer::did(true)), std::make_pair(
                                                                 op::say(
                                                                     9,
                                                                     "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                 answer::did(
                                                                     false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::finish(8), answer::did(true)),
          std::make_pair(op::listen_(), answer::did(true)), std::make_pair(
                                                                op::hearall(
                                                                    8,
                                                                    INT64_C(4)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::say(8, "bcd"), answer::did(false)),
          std::make_pair(op::connect_(1), answer::did(true)),
          std::make_pair(op::accept_(1), answer::did(true)),
          std::make_pair(op::say(12, "bcd"), answer::did(true)),
          std::make_pair(op::finish(10), answer::did(true)),
          std::make_pair(op::say(12, "bcd"), answer::did(true)), std::make_pair(
                                                                     op::hearexactly(9, INT64_C(4)),
                                                                     answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(9), answer::did(true)),
          std::make_pair(op::say(13, "efghij"), answer::did(true)),
          std::make_pair(
              op::hear(13, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hearall(
                                                                      11,
                                                                      INT64_C(4)),
                                                                  answer::got(std::make_optional<std::string>(std::string("hij")))),
          std::make_pair(
              op::hearexactly(9, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hear(10, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearall(9, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::finish(10), answer::did(true)),
          std::make_pair(op::connect_(1), answer::did(true)), std::make_pair(
                                                                  op::say(
                                                                      10,
                                                                      "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                  answer::did(
                                                                      false)),
          std::make_pair(op::say(10, "efghij"), answer::did(false)),
          std::make_pair(
              op::hearall(11, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::limit(13, INT64_C(30)), answer::did(true)),
          std::make_pair(op::limit(14, INT64_C(30)), answer::did(true)),
          std::make_pair(op::say(10, ""), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(14, "efghij"), answer::did(true)),
          std::make_pair(op::hearexactly(11, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::say(
                  12,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::limit(14, INT64_C(30)), answer::did(true)),
          std::make_pair(op::say(14, "efghij"), answer::did(true)),
          std::make_pair(
              op::hearexactly(12, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("efg")))),
          std::make_pair(
              op::hearexactly(11, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::limit(14, INT64_C(30)), answer::did(true)),
          std::make_pair(
              op::hearexactly(14, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(10, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(1), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::hangup(0), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    0,
                                                                    INT64_C(1)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(1, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(1, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, ""), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     1,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearall(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(1, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(1, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      1,
                                                                      INT64_C(0)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::finish(3), answer::did(true)), std::make_pair(
                                                                op::hearall(
                                                                    0,
                                                                    INT64_C(
                                                                        5000)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(
              op::say(
                  2,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(4, "a"), answer::did(true)),
          std::make_pair(op::say(4, "bcd"), answer::did(true)),
          std::make_pair(op::say(4, ""), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hear(
                                                                      1,
                                                                      INT64_C(0)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hear(2, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hangup(1), answer::did(true)),
          std::make_pair(op::say(4, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        1,
                                                                        INT64_C(
                                                                            0)),
                                                                    answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(2, "bcd"), answer::did(true)),
          std::make_pair(op::limit(1, INT64_C(0)), answer::did(false)),
          std::make_pair(op::say(3, ""), answer::did(true)),
          std::make_pair(op::say(3, "efghij"), answer::did(false)),
          std::make_pair(op::say(5, "bcd"), answer::did(true)),
          std::make_pair(op::say(5, "a"), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::finish(7), answer::did(true)),
          std::make_pair(op::say(5, "efghij"), answer::did(true)),
          std::make_pair(
              op::hearexactly(6, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("zz")))),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      6,
                                                                      INT64_C(3)),
                                                                  answer::got(std::make_optional<std::string>(std::string("zzz")))),
          std::make_pair(
              op::hearexactly(7, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(8, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        11,
                                                                        INT64_C(
                                                                            1)),
                                                                    answer::got(std::make_optional<std::string>(std::string("b")))),
          std::make_pair(
              op::hearexactly(10, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("a")))),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     12,
                                                                     INT64_C(4)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::say(
                                                                      10,
                                                                      "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                  answer::did(
                                                                      true)),
          std::make_pair(op::say(9, "a"), answer::did(true)),
          std::make_pair(op::hangup(13), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     12,
                                                                     INT64_C(4)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(10, "bcd"), answer::did(true)),
          std::make_pair(op::hangup(11), answer::did(true)), std::make_pair(
                                                                 op::hearall(
                                                                     10,
                                                                     INT64_C(4)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::hearexactly(13, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(11, ""), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(11), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::hangup(13), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     16,
                                                                     INT64_C(3)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::stop(0), answer::did(true)), std::make_pair(
                                                              op::hear(
                                                                  13,
                                                                  INT64_C(0)),
                                                              answer::got(
                                                                  std::optional<
                                                                      std::string>())),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::finish(15), answer::did(true)), std::make_pair(
                                                                 op::hearall(
                                                                     12,
                                                                     INT64_C(
                                                                         5000)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hear(13, INT64_C(0)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hearexactly(
                                                                      15,
                                                                      INT64_C(3)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(
              op::hear(12, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hear(12, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(12, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(13), answer::did(true)), std::make_pair(
                                                                 op::say(
                                                                     15,
                                                                     "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                 answer::did(
                                                                     false)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(
              op::hearexactly(12, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::say(
                  12,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::hear(13, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearall(12, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(
              op::hearall(12, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(14, ""), answer::did(true)),
          std::make_pair(op::limit(14, INT64_C(30)), answer::did(true)),
          std::make_pair(
              op::hearall(12, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(12, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(12, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(12, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(16, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hear(12, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string(""))))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(1, "a"), answer::did(true)),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::say(1, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        0,
                                                                        INT64_C(
                                                                            3)),
                                                                    answer::got(std::make_optional<std::string>(std::string("abc")))),
          std::make_pair(
              op::say(
                  1,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::say(0, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::say(
                                                                        0,
                                                                        "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                    answer::did(
                                                                        true)),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearexactly(0, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("dzz")))),
          std::make_pair(
              op::hearexactly(0, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("z")))),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::say(0, "bcd"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::say(0, "efghij"), answer::did(true)),
          std::make_pair(
              op::hearexactly(0, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("zzzz")))),
          std::make_pair(
              op::say(
                  0,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::finish(1), answer::did(true)),
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::limit(1, INT64_C(30)), answer::did(true)),
          std::make_pair(op::say(0, "efghij"), answer::did(true)),
          std::make_pair(op::hearall(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::limit(1, INT64_C(0)), answer::did(true)),
          std::make_pair(
              op::hearexactly(1, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("bcdz")))),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::say(1, "efghij"), answer::did(false)),
          std::make_pair(
              op::hearexactly(1, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("zzz")))),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::limit(1, INT64_C(30)), answer::did(true)),
          std::make_pair(op::say(0, "efghij"), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)), std::make_pair(
                                                                   op::hear(
                                                                       0,
                                                                       INT64_C(
                                                                           0)),
                                                                   answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(
              op::say(
                  0,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(1, "a"), answer::did(false)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)), std::make_pair(
                                                                   op::hearall(
                                                                       1,
                                                                       INT64_C(
                                                                           4)),
                                                                   answer::got(
                                                                       std::optional<
                                                                           std::string>())),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(1, "bcd"), answer::did(false)),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::say(0, "bcd"), answer::did(false)),
          std::make_pair(
              op::say(
                  1,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::finish(1), answer::did(true)),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(
              op::hear(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(1, ""), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(0, ""), answer::did(true))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(0, "efghij"), answer::did(true)),
          std::make_pair(op::say(1, "efghij"), answer::did(true)),
          std::make_pair(
              op::hearexactly(0, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("efg")))),
          std::make_pair(op::limit(1, INT64_C(0)), answer::did(true)),
          std::make_pair(op::say(0, "bcd"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::say(
                                                                     0,
                                                                     "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                 answer::did(
                                                                     true)),
          std::make_pair(op::say(0, "efghij"), answer::did(true)),
          std::make_pair(op::limit(2, INT64_C(30)), answer::did(true)),
          std::make_pair(
              op::hear(3, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(2, "efghij"), answer::did(true)),
          std::make_pair(op::hearexactly(2, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(3, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        0,
                                                                        INT64_C(
                                                                            1)),
                                                                    answer::got(std::make_optional<std::string>(std::string("h")))),
          std::make_pair(op::hearexactly(2, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(3, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("efgh")))),
          std::make_pair(
              op::hearexactly(1, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(2, "a"), answer::did(true)), std::make_pair(
                                                                  op::hear(
                                                                      2,
                                                                      INT64_C(3)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(0)), answer::did(true)),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearall(1, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string(
                  "efghijbcdzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzefghij")))),
          std::make_pair(
              op::hearexactly(1, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(2, "efghij"), answer::did(true)),
          std::make_pair(op::say(0, "a"), answer::did(false)), std::make_pair(
                                                                   op::hear(
                                                                       1,
                                                                       INT64_C(
                                                                           2)),
                                                                   answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(2, "efghij"), answer::did(true)),
          std::make_pair(op::say(1, ""), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::limit(2, INT64_C(0)), answer::did(true)),
          std::make_pair(
              op::hear(1, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::limit(2, INT64_C(0)), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(2, "efghij"), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(2, "efghij"), answer::did(true)),
          std::make_pair(
              op::hear(1, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::limit(5, INT64_C(30)), answer::did(true)),
          std::make_pair(op::finish(4), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    1,
                                                                    INT64_C(4)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(
              op::hear(1, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hangup(5), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      5,
                                                                      INT64_C(4)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::say(4, ""), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      5,
                                                                      INT64_C(4)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::say(4, "bcd"), answer::did(false)),
          std::make_pair(op::finish(5), answer::did(true)),
          std::make_pair(op::hangup(8), answer::did(true)), std::make_pair(
                                                                op::hearall(
                                                                    8,
                                                                    INT64_C(
                                                                        5000)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::say(8, "bcd"), answer::did(false)),
          std::make_pair(
              op::say(
                  8,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::hearall(8, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(6, "bcd"), answer::did(true)),
          std::make_pair(
              op::hearexactly(9, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("b")))),
          std::make_pair(op::say(6, "bcd"), answer::did(true)),
          std::make_pair(op::say(9, "bcd"), answer::did(true)),
          std::make_pair(op::hear(8, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::limit(6, INT64_C(0)), answer::did(true)),
          std::make_pair(op::hearexactly(8, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::say(
                  5,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::hearexactly(8, INT64_C(2)),
                         answer::got(std::optional<std::string>()))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(1, "a"), answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(true)),
          std::make_pair(op::hearexactly(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(0, "a"), answer::did(true)), std::make_pair(
                                                                  op::hearall(
                                                                      0,
                                                                      INT64_C(4)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::limit(1, INT64_C(30)), answer::did(true)),
          std::make_pair(op::hearexactly(0, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(0, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        0,
                                                                        INT64_C(
                                                                            3)),
                                                                    answer::got(
                                                                        std::optional<
                                                                            std::string>())),
          std::make_pair(op::say(1, ""), answer::did(true)), std::make_pair(
                                                                 op::hearall(
                                                                     1,
                                                                     INT64_C(
                                                                         5000)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::hear(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(1, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearall(
                                                                        0,
                                                                        INT64_C(
                                                                            5000)),
                                                                    answer::got(
                                                                        std::optional<
                                                                            std::string>())),
          std::make_pair(op::limit(1, INT64_C(0)), answer::did(true)),
          std::make_pair(op::say(0, "efghij"), answer::did(true)),
          std::make_pair(op::finish(1), answer::did(true)),
          std::make_pair(op::say(0, ""), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     0,
                                                                     INT64_C(1)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::say(
                  0,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearall(
                                                                      1,
                                                                      INT64_C(4)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     0,
                                                                     INT64_C(1)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(
              op::say(
                  4,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::say(2, "a"), answer::did(true)),
          std::make_pair(op::finish(1), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    3,
                                                                    INT64_C(0)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::say(1, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hearexactly(4, INT64_C(0)),
                                                                     answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     2,
                                                                     INT64_C(3)),
                                                                 answer::got(std::make_optional<std::string>(std::string("zzz")))),
          std::make_pair(
              op::hear(4, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("a")))),
          std::make_pair(op::say(5, "a"), answer::did(true)),
          std::make_pair(op::say(4, "efghij"), answer::did(true)),
          std::make_pair(
              op::hearexactly(5, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(2, "efghij"), answer::did(true)),
          std::make_pair(
              op::say(
                  6,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::limit(2, INT64_C(30)), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(4, "bcd"), answer::did(true)),
          std::make_pair(op::limit(8, INT64_C(30)), answer::did(true)),
          std::make_pair(
              op::hear(5, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearexactly(5, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(8, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(8, "efghij"), answer::did(true)),
          std::make_pair(op::say(8, "bcd"), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::limit(6, INT64_C(30)), answer::did(true)),
          std::make_pair(op::say(8, "a"), answer::did(true)),
          std::make_pair(op::finish(6), answer::did(true)),
          std::make_pair(op::say(9, ""), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(10, "efghij"), answer::did(true)),
          std::make_pair(op::limit(7, INT64_C(30)), answer::did(true)),
          std::make_pair(op::say(10, "a"), answer::did(true)), std::make_pair(
                                                                   op::hearexactly(
                                                                       9,
                                                                       INT64_C(
                                                                           0)),
                                                                   answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(9, "efghij"), answer::did(true)),
          std::make_pair(op::say(11, "efghij"), answer::did(true)),
          std::make_pair(op::say(9, ""), answer::did(true)), std::make_pair(
                                                                 op::hearall(
                                                                     8,
                                                                     INT64_C(4)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(
              op::say(
                  9,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::finish(11), answer::did(true)),
          std::make_pair(
              op::hearexactly(9, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("efgh")))),
          std::make_pair(op::hear(8, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::say(
                  8,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::finish(11), answer::did(true)),
          std::make_pair(op::say(11, "a"), answer::did(false)),
          std::make_pair(
              op::hearexactly(11, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::say(
                  9,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::say(11, "efghij"), answer::did(false))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::say(
                                                                      0,
                                                                      "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                  answer::did(
                                                                      true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::finish(5), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::stop(0), answer::did(true)), std::make_pair(
                                                              op::hearexactly(
                                                                  5,
                                                                  INT64_C(2)),
                                                              answer::got(
                                                                  std::optional<
                                                                      std::string>())),
          std::make_pair(op::hangup(3), answer::did(true)),
          std::make_pair(op::say(3, "a"), answer::did(false)),
          std::make_pair(op::say(3, "bcd"), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hearall(
                                                                      3,
                                                                      INT64_C(
                                                                          5000)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::say(5, ""), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     3,
                                                                     INT64_C(2)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::finish(2), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hearexactly(
                                                                      4,
                                                                      INT64_C(4)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(
              op::say(
                  5,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::hearexactly(6, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hear(3, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(1), answer::did(true)),
          std::make_pair(op::say(6, ""), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     6,
                                                                     INT64_C(4)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hear(
                                                                      3,
                                                                      INT64_C(1)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::hearexactly(5, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(5, "a"), answer::did(false)), std::make_pair(
                                                                   op::hearexactly(
                                                                       6,
                                                                       INT64_C(
                                                                           1)),
                                                                   answer::got(
                                                                       std::optional<
                                                                           std::string>())),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(7, "bcd"), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)), std::make_pair(
                                                                   op::hear(
                                                                       3,
                                                                       INT64_C(
                                                                           4)),
                                                                   answer::got(
                                                                       std::optional<
                                                                           std::string>())),
          std::make_pair(op::finish(5), answer::did(true)),
          std::make_pair(op::hangup(6), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    3,
                                                                    INT64_C(4)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::hearexactly(5, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hangup(6), answer::did(true)),
          std::make_pair(op::finish(7), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    6,
                                                                    INT64_C(3)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::finish(7), answer::did(true)),
          std::make_pair(op::say(5, "bcd"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::say(6, "a"), answer::did(false)),
          std::make_pair(op::say(5, "bcd"), answer::did(false)),
          std::make_pair(op::say(5, "bcd"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)), std::make_pair(
                                                                   op::hearexactly(
                                                                       3,
                                                                       INT64_C(
                                                                           0)),
                                                                   answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(5, "a"), answer::did(false)),
          std::make_pair(op::accept_(1), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::say(6, ""), answer::did(true)),
          std::make_pair(op::say(6, "bcd"), answer::did(false)),
          std::make_pair(op::say(8, "bcd"), answer::did(true)),
          std::make_pair(
              op::hearexactly(7, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("bc")))),
          std::make_pair(op::say(4, ""), answer::did(true)),
          std::make_pair(op::say(6, "efghij"), answer::did(false)),
          std::make_pair(op::say(5, "efghij"), answer::did(false)),
          std::make_pair(
              op::hearexactly(5, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::finish(5), answer::did(true)),
          std::make_pair(
              op::hearexactly(8, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("bc")))),
          std::make_pair(op::finish(7), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::stop(1), answer::did(true)),
          std::make_pair(op::connect_(1), answer::did(false)),
          std::make_pair(op::connect_(1), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::hearexactly(4, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(8), answer::did(true)),
          std::make_pair(op::hear(6, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hear(6, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::hangup(7), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::listen_(), answer::did(true))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(1, "bcd"), answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(0)), answer::did(true)),
          std::make_pair(op::say(1, "a"), answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(true)),
          std::make_pair(op::say(0, "a"), answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(0)), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::finish(4), answer::did(true)),
          std::make_pair(op::say(3, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        2,
                                                                        INT64_C(
                                                                            2)),
                                                                    answer::got(std::make_optional<std::string>(std::string("bc")))),
          std::make_pair(op::say(4, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hear(3, INT64_C(0)),
                                                                     answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::say(
                  1,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::say(2, "a"), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      0,
                                                                      INT64_C(2)),
                                                                  answer::got(std::make_optional<std::string>(std::string("bc")))),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    1,
                                                                    INT64_C(1)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "a")))),
          std::make_pair(op::say(2, "efghij"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::finish(3), answer::did(true)),
          std::make_pair(op::finish(2), answer::did(true)), std::make_pair(
                                                                op::hearall(
                                                                    1,
                                                                    INT64_C(4)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::hearall(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::finish(2), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hear(
                                                                      2,
                                                                      INT64_C(3)),
                                                                  answer::got(std::make_optional<std::string>(std::string("d")))),
          std::make_pair(
              op::hearexactly(3, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("aef")))),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::listen_(), answer::did(true)), std::make_pair(
                                                                op::hearall(
                                                                    2,
                                                                    INT64_C(
                                                                        5000)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::say(2, "efghij"), answer::did(false)),
          std::make_pair(
              op::hearall(1, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, "bcd"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)), std::make_pair(
                                                                   op::hearexactly(
                                                                       1,
                                                                       INT64_C(
                                                                           1)),
                                                                   answer::got(
                                                                       std::optional<
                                                                           std::string>())),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(true)),
          std::make_pair(op::hearexactly(1, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hearall(
                                                                      1,
                                                                      INT64_C(
                                                                          5000)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(4, "efghij"), answer::did(false)),
          std::make_pair(
              op::hearall(2, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(4, "a"), answer::did(false)), std::make_pair(
                                                                   op::hearall(
                                                                       2,
                                                                       INT64_C(
                                                                           4)),
                                                                   answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(1, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(4, "a"), answer::did(false)), std::make_pair(
                                                                   op::hearexactly(
                                                                       1,
                                                                       INT64_C(
                                                                           1)),
                                                                   answer::got(
                                                                       std::optional<
                                                                           std::string>())),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)), std::make_pair(
                                                                   op::hearexactly(
                                                                       3,
                                                                       INT64_C(
                                                                           3)),
                                                                   answer::got(std::make_optional<std::string>(std::string("ghi")))),
          std::make_pair(op::connect_(0), answer::did(false)), std::make_pair(
                                                                   op::hearexactly(
                                                                       1,
                                                                       INT64_C(
                                                                           4)),
                                                                   answer::got(
                                                                       std::optional<
                                                                           std::string>())),
          std::make_pair(op::finish(0), answer::did(true)), std::make_pair(
                                                                op::say(
                                                                    1,
                                                                    "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                answer::did(
                                                                    true)),
          std::make_pair(op::connect_(0), answer::did(false)), std::make_pair(
                                                                   op::hearall(
                                                                       3,
                                                                       INT64_C(
                                                                           4)),
                                                                   answer::got(std::make_optional<std::string>(std::string("j")))),
          std::make_pair(op::say(4, "efghij"), answer::did(false)),
          std::make_pair(op::say(3, "bcd"), answer::did(false)),
          std::make_pair(op::finish(1), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    2,
                                                                    INT64_C(0)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(
              op::hear(2, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, "a"), answer::did(false)),
          std::make_pair(op::say(1, ""), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     3,
                                                                     INT64_C(4)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::hearexactly(4, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::say(4, "bcd"), answer::did(false)),
          std::make_pair(op::hearexactly(2, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(4, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(
              op::say(
                  4,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(
              op::hearexactly(3, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(3, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(
              op::hearall(1, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::finish(3), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(3, "efghij"), answer::did(false)),
          std::make_pair(
              op::hear(3, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::connect_(1), answer::did(true)),
          std::make_pair(op::finish(2), answer::did(true))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::say(
                                                                     0,
                                                                     "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                 answer::did(
                                                                     true)),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(true)),
          std::make_pair(op::hearall(1, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(0, "efghij"), answer::did(true)),
          std::make_pair(op::limit(1, INT64_C(30)), answer::did(true)),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hear(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(0, ""), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     0,
                                                                     INT64_C(1)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::say(0, "efghij"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      2,
                                                                      INT64_C(0)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::say(
                  0,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::hearexactly(0, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hear(0, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(3, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::say(
                                                                        0,
                                                                        "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                    answer::did(
                                                                        true)),
          std::make_pair(op::say(3, "efghij"), answer::did(true)),
          std::make_pair(op::say(2, ""), answer::did(true)),
          std::make_pair(op::limit(2, INT64_C(30)), answer::did(true)),
          std::make_pair(op::hear(2, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hear(0, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(0, "efghij"), answer::did(true)),
          std::make_pair(op::say(3, ""), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hear(
                                                                      0,
                                                                      INT64_C(0)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     2,
                                                                     INT64_C(4)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(4), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    6,
                                                                    INT64_C(1)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "b")))),
          std::make_pair(op::say(3, ""), answer::did(true)),
          std::make_pair(op::finish(2), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    6,
                                                                    INT64_C(1)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "c")))),
          std::make_pair(
              op::hearexactly(6, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(3, "bcd"), answer::did(true)),
          std::make_pair(op::finish(2), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    5,
                                                                    INT64_C(2)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(
              op::hearexactly(3, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearall(
                                                                     7,
                                                                     INT64_C(4)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(8, "efghij"), answer::did(true)),
          std::make_pair(
              op::hear(5, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(9), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    7,
                                                                    INT64_C(0)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::say(6, "efghij"), answer::did(true)),
          std::make_pair(
              op::hear(5, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hear(7, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearall(5, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      9,
                                                                      INT64_C(3)),
                                                                  answer::got(std::make_optional<std::string>(std::string("efg")))),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     9,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hangup(8), answer::did(true)),
          std::make_pair(op::hangup(10), answer::did(true)),
          std::make_pair(op::say(7, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hear(
                                                                        10,
                                                                        INT64_C(
                                                                            1)),
                                                                    answer::got(
                                                                        std::optional<
                                                                            std::string>())),
          std::make_pair(op::say(9, ""), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     7,
                                                                     INT64_C(2)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::hearexactly(8, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(7, ""), answer::did(true)), std::make_pair(
                                                                 op::hearall(
                                                                     10,
                                                                     INT64_C(
                                                                         5000)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::say(9, "a"), answer::did(false)), std::make_pair(
                                                                   op::say(
                                                                       9,
                                                                       "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                   answer::did(
                                                                       false)),
          std::make_pair(op::hangup(11), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     7,
                                                                     INT64_C(2)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(7, "efghij"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::limit(12, INT64_C(30)), answer::did(true)),
          std::make_pair(op::hearexactly(11, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(9, ""), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::hearexactly(12, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(10, "a"), answer::did(false)),
          std::make_pair(op::hearexactly(12, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(12, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(
              op::say(
                  11,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(
              op::say(
                  13,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::hearexactly(11, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(11, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string(""))))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(0, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        0,
                                                                        INT64_C(
                                                                            0)),
                                                                    answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hear(1, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("b")))),
          std::make_pair(op::say(1, ""), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     0,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::limit(1, INT64_C(0)), answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(true)),
          std::make_pair(
              op::hearexactly(1, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("cd")))),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::limit(2, INT64_C(30)), answer::did(true)),
          std::make_pair(op::hearexactly(0, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(0), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    0,
                                                                    INT64_C(0)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(1, "efghij"), answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(true)),
          std::make_pair(
              op::say(
                  0,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::hearexactly(1, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::limit(0, INT64_C(0)), answer::did(true)),
          std::make_pair(op::say(1, "bcd"), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::say(0, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hearexactly(0, INT64_C(3)),
                                                                     answer::got(std::make_optional<std::string>(std::string("efg")))),
          std::make_pair(
              op::hearall(1, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::limit(2, INT64_C(30)), answer::did(true)),
          std::make_pair(op::hearall(2, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(3, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        2,
                                                                        INT64_C(
                                                                            4)),
                                                                    answer::got(
                                                                        std::optional<
                                                                            std::string>())),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      0,
                                                                      INT64_C(0)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(1, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearall(1, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(1, "bcd"), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    3,
                                                                    INT64_C(0)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      1,
                                                                      INT64_C(3)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::say(5, "bcd"), answer::did(true)),
          std::make_pair(op::say(1, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        5,
                                                                        INT64_C(
                                                                            0)),
                                                                    answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(4, "efghij"), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(4, ""), answer::did(true)),
          std::make_pair(op::limit(4, INT64_C(30)), answer::did(true)),
          std::make_pair(op::finish(6), answer::did(true)),
          std::make_pair(op::say(4, "a"), answer::did(true)), std::make_pair(
                                                                  op::hear(
                                                                      4,
                                                                      INT64_C(1)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::hearall(4, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(4, ""), answer::did(true)), std::make_pair(
                                                                 op::say(
                                                                     6,
                                                                     "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                 answer::did(
                                                                     false)),
          std::make_pair(op::hearexactly(4, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(6, ""), answer::did(true)),
          std::make_pair(op::limit(6, INT64_C(30)), answer::did(true)),
          std::make_pair(op::limit(8, INT64_C(30)), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(10, "bcd"), answer::did(true)), std::make_pair(
                                                                     op::say(
                                                                         10,
                                                                         "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                     answer::did(
                                                                         true)),
          std::make_pair(op::say(9, ""), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     6,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::stop(0), answer::did(true)), std::make_pair(
                                                              op::hearall(
                                                                  6,
                                                                  INT64_C(5000)),
                                                              answer::got(
                                                                  std::optional<
                                                                      std::string>())),
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::say(6, "efghij"), answer::did(false)),
          std::make_pair(
              op::hearall(10, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::finish(10), answer::did(true)),
          std::make_pair(op::say(9, "a"), answer::did(true)),
          std::make_pair(
              op::hearall(10, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::finish(7), answer::did(true)),
          std::make_pair(op::say(6, "bcd"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::connect_(1), answer::did(true)),
          std::make_pair(
              op::say(
                  9,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::hangup(9), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::hearexactly(10, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::limit(11, INT64_C(0)), answer::did(true)),
          std::make_pair(op::finish(10), answer::did(true)),
          std::make_pair(op::say(7, "efghij"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::hearall(9, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(
              op::hear(10, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::limit(8, INT64_C(30)), answer::did(true)),
          std::make_pair(op::say(7, ""), answer::did(true)),
          std::make_pair(op::say(8, "bcd"), answer::did(true))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(0, "bcd"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(2, "bcd"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::hangup(1), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::say(4, "bcd"), answer::did(true)),
          std::make_pair(op::listen_(), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    3,
                                                                    INT64_C(4)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::limit(4, INT64_C(0)), answer::did(true)),
          std::make_pair(op::hearexactly(5, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(4, "a"), answer::did(true)),
          std::make_pair(op::finish(6), answer::did(true)),
          std::make_pair(op::say(6, ""), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::hangup(5), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    3,
                                                                    INT64_C(1)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::finish(3), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    4,
                                                                    INT64_C(0)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::hangup(6), answer::did(true)),
          std::make_pair(op::limit(6, INT64_C(0)), answer::did(false)),
          std::make_pair(op::finish(4), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)), std::make_pair(
                                                                   op::say(
                                                                       3,
                                                                       "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                   answer::did(
                                                                       false)),
          std::make_pair(op::hearexactly(5, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::limit(6, INT64_C(30)), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hear(
                                                                      5,
                                                                      INT64_C(1)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::hearall(5, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(2), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hearexactly(
                                                                      3,
                                                                      INT64_C(2)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::hear(5, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::hangup(6), answer::did(true)),
          std::make_pair(op::finish(6), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    2,
                                                                    INT64_C(1)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "b")))),
          std::make_pair(op::say(5, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hearexactly(3, INT64_C(2)),
                                                                     answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(4, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("bcd")))),
          std::make_pair(op::say(4, ""), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     2,
                                                                     INT64_C(1)),
                                                                 answer::got(std::make_optional<std::string>(std::string("c")))),
          std::make_pair(
              op::hear(4, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hearexactly(
                                                                      3,
                                                                      INT64_C(0)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(2, "efghij"), answer::did(false)),
          std::make_pair(
              op::hearexactly(3, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hear(5, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(3, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(6, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(6, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearall(4, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(4, "bcd"), answer::did(false)),
          std::make_pair(op::finish(4), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    6,
                                                                    INT64_C(1)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::limit(6, INT64_C(30)), answer::did(false)),
          std::make_pair(op::connect_(1), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hearexactly(
                                                                      6,
                                                                      INT64_C(4)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::stop(0), answer::did(true)), std::make_pair(
                                                              op::hearexactly(
                                                                  6,
                                                                  INT64_C(4)),
                                                              answer::got(
                                                                  std::optional<
                                                                      std::string>())),
          std::make_pair(op::say(4, ""), answer::did(true)),
          std::make_pair(op::say(7, "efghij"), answer::did(true)),
          std::make_pair(
              op::hear(4, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(6, "bcd"), answer::did(false)),
          std::make_pair(op::say(5, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hearexactly(3, INT64_C(2)),
                                                                     answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearall(4, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(4, "a"), answer::did(false)),
          std::make_pair(op::finish(4), answer::did(true)),
          std::make_pair(op::connect_(1), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(5, "efghij"), answer::did(false)),
          std::make_pair(op::hearexactly(4, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(4, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hear(5, INT64_C(0)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(5, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearall(5, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::say(
                  7,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::hear(5, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(8, ""), answer::did(true)),
          std::make_pair(op::hearexactly(6, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(1), answer::did(true)),
          std::make_pair(op::hearall(5, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(6, INT64_C(1)),
                         answer::got(std::optional<std::string>()))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(3, ""), answer::did(true)),
          std::make_pair(op::say(1, "efghij"), answer::did(true)),
          std::make_pair(op::say(3, "a"), answer::did(true)),
          std::make_pair(op::say(1, ""), answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(true)),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::finish(3), answer::did(true)), std::make_pair(
                                                                op::hearall(
                                                                    0,
                                                                    INT64_C(4)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(1, ""), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)), std::make_pair(
                                                                   op::hearexactly(
                                                                       0,
                                                                       INT64_C(
                                                                           4)),
                                                                   answer::got(
                                                                       std::optional<
                                                                           std::string>())),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::hangup(0), answer::did(true)),
          std::make_pair(op::finish(3), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    1,
                                                                    INT64_C(3)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(3, "efghij"), answer::did(false)),
          std::make_pair(op::finish(3), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hear(
                                                                      0,
                                                                      INT64_C(2)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::say(3, "efghij"), answer::did(false)),
          std::make_pair(op::hearexactly(1, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(3, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::hangup(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)), std::make_pair(
                                                                   op::hearexactly(
                                                                       0,
                                                                       INT64_C(
                                                                           2)),
                                                                   answer::got(
                                                                       std::optional<
                                                                           std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::hearexactly(0, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(1), answer::did(true)), std::make_pair(
                                                                  op::hear(
                                                                      0,
                                                                      INT64_C(2)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::hangup(4), answer::did(true)),
          std::make_pair(op::say(3, ""), answer::did(true)),
          std::make_pair(op::say(4, "efghij"), answer::did(false)),
          std::make_pair(op::finish(1), answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hear(
                                                                      4,
                                                                      INT64_C(0)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::say(3, "bcd"), answer::did(false)),
          std::make_pair(op::accept_(1), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     4,
                                                                     INT64_C(1)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::hearexactly(5, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearall(4, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(5, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(1), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    4,
                                                                    INT64_C(1)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(
              op::hear(5, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hear(
                                                                      4,
                                                                      INT64_C(0)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::finish(4), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    5,
                                                                    INT64_C(2)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::hearexactly(1, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(3, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(3, "a"), answer::did(false)), std::make_pair(
                                                                   op::say(
                                                                       3,
                                                                       "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                   answer::did(
                                                                       false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::limit(4, INT64_C(0)), answer::did(false)),
          std::make_pair(op::hearexactly(5, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hear(4, INT64_C(0)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(3, "efghij"), answer::did(false)),
          std::make_pair(
              op::hearexactly(3, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::connect_(1), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::stop(1), answer::did(true)),
          std::make_pair(op::say(4, "bcd"), answer::did(false)),
          std::make_pair(op::accept_(1), answer::did(false)),
          std::make_pair(op::finish(4), answer::did(true)),
          std::make_pair(
              op::say(
                  4,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(
              op::hearexactly(6, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(4, ""), answer::did(true)),
          std::make_pair(op::finish(6), answer::did(true)),
          std::make_pair(
              op::say(
                  6,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::finish(5), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(1, "a"), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::say(
                                                                     1,
                                                                     "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                 answer::did(
                                                                     true)),
          std::make_pair(op::say(0, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hear(
                                                                        0,
                                                                        INT64_C(
                                                                            1)),
                                                                    answer::got(std::make_optional<std::string>(std::string("a")))),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearall(
                                                                      0,
                                                                      INT64_C(4)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::limit(3, INT64_C(30)), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(3), answer::did(true)),
          std::make_pair(op::say(5, ""), answer::did(true)),
          std::make_pair(op::say(4, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        2,
                                                                        INT64_C(
                                                                            2)),
                                                                    answer::got(
                                                                        std::optional<
                                                                            std::string>())),
          std::make_pair(op::say(1, "a"), answer::did(true)),
          std::make_pair(op::say(1, "efghij"), answer::did(true)),
          std::make_pair(
              op::hearexactly(3, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(3, ""), answer::did(true)), std::make_pair(
                                                                 op::say(
                                                                     3,
                                                                     "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                 answer::did(
                                                                     false)),
          std::make_pair(
              op::hearall(2, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(4, "efghij"), answer::did(true)),
          std::make_pair(op::say(5, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearall(
                                                                        2,
                                                                        INT64_C(
                                                                            5000)),
                                                                    answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(3, "efghij"), answer::did(false)),
          std::make_pair(op::hearexactly(2, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::limit(5, INT64_C(30)), answer::did(true)),
          std::make_pair(op::hearall(5, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(4, ""), answer::did(true)),
          std::make_pair(op::say(2, "efghij"), answer::did(true)),
          std::make_pair(
              op::hearall(2, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(5, "efghij"), answer::did(true)),
          std::make_pair(
              op::hearexactly(2, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(1, "efghij"), answer::did(true)),
          std::make_pair(op::hearall(5, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hear(1, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("b")))),
          std::make_pair(op::hearall(3, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(1, "a"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::limit(3, INT64_C(30)), answer::did(true)),
          std::make_pair(
              op::say(
                  6,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::hearexactly(5, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::limit(4, INT64_C(0)), answer::did(true)),
          std::make_pair(
              op::hearexactly(3, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hangup(4), answer::did(true)), std::make_pair(
                                                                op::say(
                                                                    3,
                                                                    "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                answer::did(
                                                                    false)),
          std::make_pair(op::hearexactly(5, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(6, "efghij"), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearall(
                                                                     7,
                                                                     INT64_C(4)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(
              op::say(
                  6,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::hearexactly(4, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(7), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    5,
                                                                    INT64_C(2)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearall(
                                                                      6,
                                                                      INT64_C(
                                                                          5000)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(7, ""), answer::did(true)),
          std::make_pair(op::say(7, ""), answer::did(true)),
          std::make_pair(op::say(4, "a"), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     7,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(5, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::hangup(7), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(10), answer::did(true)),
          std::make_pair(op::say(9, ""), answer::did(true)),
          std::make_pair(op::hearexactly(7, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearall(11, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(7, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(11, ""), answer::did(true)),
          std::make_pair(op::hearexactly(7, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(9, ""), answer::did(true)),
          std::make_pair(
              op::hear(8, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(11, "bcd"), answer::did(true)),
          std::make_pair(op::finish(10), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(11, "bcd"), answer::did(true)),
          std::make_pair(op::say(10, "a"), answer::did(false)),
          std::make_pair(op::limit(8, INT64_C(30)), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(9), answer::did(true)),
          std::make_pair(
              op::hearexactly(12, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(9, "bcd"), answer::did(false))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::say(
                                                                     0,
                                                                     "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                 answer::did(
                                                                     true)),
          std::make_pair(
              op::hearexactly(1, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("z")))),
          std::make_pair(op::finish(1), answer::did(true)), std::make_pair(
                                                                op::say(
                                                                    0,
                                                                    "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                answer::did(
                                                                    true)),
          std::make_pair(op::say(0, "a"), answer::did(true)),
          std::make_pair(op::finish(1), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    1,
                                                                    INT64_C(4)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "zzzz")))),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      0,
                                                                      INT64_C(4)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hear(
                                                                      1,
                                                                      INT64_C(1)),
                                                                  answer::got(std::make_optional<std::string>(std::string("z")))),
          std::make_pair(op::say(3, "efghij"), answer::did(true)),
          std::make_pair(op::say(2, "a"), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(2, ""), answer::did(true)),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(3, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hear(
                                                                        0,
                                                                        INT64_C(
                                                                            2)),
                                                                    answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(2, ""), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(4, ""), answer::did(true)),
          std::make_pair(op::say(2, ""), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hear(
                                                                      4,
                                                                      INT64_C(1)),
                                                                  answer::got(std::make_optional<std::string>(std::string("a")))),
          std::make_pair(op::finish(6), answer::did(true)),
          std::make_pair(op::say(3, "a"), answer::did(true)),
          std::make_pair(op::finish(3), answer::did(true)),
          std::make_pair(op::say(4, "bcd"), answer::did(true)),
          std::make_pair(op::say(5, "a"), answer::did(true)),
          std::make_pair(op::say(6, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hearexactly(4, INT64_C(0)),
                                                                     answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(4, "bcd"), answer::did(true)),
          std::make_pair(op::say(4, ""), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     7,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(6, "bcd"), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(4, "a"), answer::did(true)),
          std::make_pair(op::finish(7), answer::did(true)),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::say(5, "a"), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      4,
                                                                      INT64_C(0)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(1), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::hangup(8), answer::did(true)),
          std::make_pair(op::limit(8, INT64_C(0)), answer::did(false)),
          std::make_pair(op::accept_(1), answer::did(true)),
          std::make_pair(op::limit(8, INT64_C(30)), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hear(
                                                                      10,
                                                                      INT64_C(0)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(7, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hearall(
                                                                      8,
                                                                      INT64_C(
                                                                          5000)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(
              op::hear(9, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(8, "efghij"), answer::did(false)),
          std::make_pair(op::say(7, "bcd"), answer::did(false)),
          std::make_pair(op::hearexactly(8, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(
              op::hear(9, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hear(6, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearall(8, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(8), answer::did(true)),
          std::make_pair(op::hearexactly(7, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::say(
                  10,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::connect_(1), answer::did(true)),
          std::make_pair(op::finish(9), answer::did(true)),
          std::make_pair(op::accept_(1), answer::did(true)),
          std::make_pair(op::hangup(12), answer::did(true)),
          std::make_pair(
              op::hear(11, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(12, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(false))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::limit(1, INT64_C(30)), answer::did(true)),
          std::make_pair(op::finish(1), answer::did(true)),
          std::make_pair(op::say(0, "a"), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      1,
                                                                      INT64_C(3)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hangup(0), answer::did(true)),
          std::make_pair(op::say(1, "bcd"), answer::did(false)),
          std::make_pair(op::say(0, "bcd"), answer::did(false)),
          std::make_pair(op::say(1, "efghij"), answer::did(false)),
          std::make_pair(op::hearexactly(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearall(0, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::say(
                  0,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(
              op::say(
                  0,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::hear(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hear(0, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::say(
                                                                      2,
                                                                      "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                  answer::did(
                                                                      true)),
          std::make_pair(op::say(1, "efghij"), answer::did(false)),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(false)),
          std::make_pair(op::say(1, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hear(0, INT64_C(0)),
                                                                     answer::got(std::optional<std::string>())),
          std::make_pair(op::hearall(0, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(0, "bcd"), answer::did(false)),
          std::make_pair(op::hangup(2), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    2,
                                                                    INT64_C(1)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(2, "a"), answer::did(false)), std::make_pair(
                                                                   op::hearall(
                                                                       0,
                                                                       INT64_C(
                                                                           4)),
                                                                   answer::got(
                                                                       std::optional<
                                                                           std::string>())),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(0, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hear(2, INT64_C(1)),
                                                                     answer::got(std::optional<std::string>())),
          std::make_pair(op::hangup(1), answer::did(true)),
          std::make_pair(op::say(2, "efghij"), answer::did(false)),
          std::make_pair(op::hear(1, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(1), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(2, "efghij"), answer::did(false)),
          std::make_pair(op::hearexactly(1, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearall(0, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::say(
                  3,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(op::hearall(4, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(5, "efghij"), answer::did(true)),
          std::make_pair(
              op::hearexactly(5, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(5, "bcd"), answer::did(true)),
          std::make_pair(op::say(5, "a"), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      2,
                                                                      INT64_C(2)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::finish(2), answer::did(true)), std::make_pair(
                                                                op::say(
                                                                    6,
                                                                    "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                answer::did(
                                                                    true)),
          std::make_pair(op::finish(4), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    2,
                                                                    INT64_C(1)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::hearexactly(2, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::hangup(4), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(5, "efghij"), answer::did(true)),
          std::make_pair(op::hangup(7), answer::did(true)),
          std::make_pair(op::finish(5), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(8, "a"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::finish(10), answer::did(true)),
          std::make_pair(op::say(9, ""), answer::did(true)), std::make_pair(
                                                                 op::say(
                                                                     8,
                                                                     "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                 answer::did(
                                                                     true)),
          std::make_pair(
              op::say(
                  7,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(9), answer::did(true)),
          std::make_pair(op::say(11, "efghij"), answer::did(true)),
          std::make_pair(
              op::hear(10, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(12, ""), answer::did(true)),
          std::make_pair(
              op::say(
                  9,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(
              op::hearexactly(12, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("zz")))),
          std::make_pair(op::finish(10), answer::did(true)),
          std::make_pair(op::hearexactly(8, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::hearexactly(11, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(10, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(3, "efghij"), answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(true)),
          std::make_pair(op::say(0, "a"), answer::did(true)),
          std::make_pair(op::limit(1, INT64_C(0)), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(1, "a"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      5,
                                                                      INT64_C(0)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearexactly(2, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("ef")))),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(5), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    4,
                                                                    INT64_C(0)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::finish(6), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::limit(7, INT64_C(30)), answer::did(true)),
          std::make_pair(op::hear(7, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(7, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     7,
                                                                     INT64_C(2)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(
              op::hearexactly(9, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearexactly(5, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(9, "efghij"), answer::did(true)),
          std::make_pair(op::hangup(9), answer::did(true)),
          std::make_pair(op::say(5, "efghij"), answer::did(false)),
          std::make_pair(
              op::hearexactly(5, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("efg")))),
          std::make_pair(op::say(8, ""), answer::did(true)),
          std::make_pair(op::say(7, "a"), answer::did(true)),
          std::make_pair(op::say(6, "a"), answer::did(false)),
          std::make_pair(op::finish(7), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearall(
                                                                     9,
                                                                     INT64_C(
                                                                         5000)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::hearexactly(10, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hear(10, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(11, "a"), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::limit(11, INT64_C(30)), answer::did(true)),
          std::make_pair(op::say(13, "bcd"), answer::did(true)),
          std::make_pair(op::say(12, "efghij"), answer::did(true)),
          std::make_pair(op::say(9, "efghij"), answer::did(false)),
          std::make_pair(op::hear(9, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::hangup(12), answer::did(true)),
          std::make_pair(op::finish(14), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::limit(12, INT64_C(0)), answer::did(false)),
          std::make_pair(op::say(12, ""), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     14,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::finish(14), answer::did(true)),
          std::make_pair(op::say(14, "bcd"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      15,
                                                                      INT64_C(2)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(16, "bcd"), answer::did(true)),
          std::make_pair(
              op::hear(15, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearexactly(15, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::limit(18, INT64_C(0)), answer::did(true)),
          std::make_pair(
              op::hearexactly(17, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("b")))),
          std::make_pair(
              op::hearexactly(16, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(15, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(15, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearexactly(17, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("c")))),
          std::make_pair(op::finish(17), answer::did(true)),
          std::make_pair(
              op::hearexactly(15, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(15, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(16, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(17, "efghij"), answer::did(false)),
          std::make_pair(op::say(17, "bcd"), answer::did(false)),
          std::make_pair(op::say(15, "bcd"), answer::did(true)),
          std::make_pair(
              op::hearall(16, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string(""))))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(0, "efghij"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(0, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        1,
                                                                        INT64_C(
                                                                            3)),
                                                                    answer::got(std::make_optional<std::string>(std::string("efg")))),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(true)),
          std::make_pair(op::say(1, "bcd"), answer::did(true)),
          std::make_pair(op::say(2, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        1,
                                                                        INT64_C(
                                                                            3)),
                                                                    answer::got(std::make_optional<std::string>(std::string("hij")))),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(3), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::hangup(5), answer::did(true)),
          std::make_pair(op::finish(4), answer::did(true)),
          std::make_pair(op::say(3, "efghij"), answer::did(false)),
          std::make_pair(op::hearall(5, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(6), answer::did(true)),
          std::make_pair(op::say(6, "efghij"), answer::did(false)),
          std::make_pair(
              op::hear(6, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearall(5, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(7, ""), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     6,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearall(6, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearall(6, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::limit(5, INT64_C(0)), answer::did(false)),
          std::make_pair(op::hear(5, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(5), answer::did(true)),
          std::make_pair(op::say(6, ""), answer::did(true)),
          std::make_pair(op::say(4, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hearexactly(8, INT64_C(1)),
                                                                     answer::got(std::optional<std::string>())),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::say(
                                                                     5,
                                                                     "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                 answer::did(
                                                                     false)),
          std::make_pair(op::say(7, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hear(
                                                                        5,
                                                                        INT64_C(
                                                                            0)),
                                                                    answer::got(
                                                                        std::optional<
                                                                            std::string>())),
          std::make_pair(op::say(5, "a"), answer::did(false)), std::make_pair(
                                                                   op::hearall(
                                                                       8,
                                                                       INT64_C(
                                                                           4)),
                                                                   answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hear(
                                                                      8,
                                                                      INT64_C(0)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(8, ""), answer::did(true)),
          std::make_pair(op::limit(9, INT64_C(30)), answer::did(true)),
          std::make_pair(
              op::hear(8, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(7, "efghij"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hearexactly(
                                                                      9,
                                                                      INT64_C(0)),
                                                                  answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(11, "a"), answer::did(true)), std::make_pair(
                                                                   op::hear(
                                                                       8,
                                                                       INT64_C(
                                                                           1)),
                                                                   answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(10, "a"), answer::did(true)),
          std::make_pair(op::limit(7, INT64_C(0)), answer::did(true)),
          std::make_pair(op::limit(7, INT64_C(0)), answer::did(true)),
          std::make_pair(
              op::hearexactly(8, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(8, ""), answer::did(true)),
          std::make_pair(op::say(11, "efghij"), answer::did(true)),
          std::make_pair(
              op::hearall(8, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(9, "efghij"), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(12), answer::did(true)),
          std::make_pair(op::hearexactly(8, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(11, "a"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(12, "a"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(12, "efghij"), answer::did(false)),
          std::make_pair(op::say(13, "bcd"), answer::did(true)),
          std::make_pair(
              op::hearexactly(12, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("a")))),
          std::make_pair(op::limit(12, INT64_C(30)), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(12, "a"), answer::did(false)),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::limit(13, INT64_C(0)), answer::did(true)),
          std::make_pair(op::hearexactly(12, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::finish(15), answer::did(true)),
          std::make_pair(
              op::hearexactly(16, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("bc")))),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(
              op::hear(13, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(12, ""), answer::did(true)),
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::hearexactly(14, INT64_C(2)),
                         answer::got(std::optional<std::string>()))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::hangup(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(1, ""), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     0,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(2, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::say(
                                                                        2,
                                                                        "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                    answer::did(
                                                                        true)),
          std::make_pair(op::limit(2, INT64_C(0)), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::finish(1), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    0,
                                                                    INT64_C(0)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hear(
                                                                      0,
                                                                      INT64_C(2)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(
              op::hearexactly(2, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hear(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::say(
                                                                      0,
                                                                      "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                  answer::did(
                                                                      false)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     8,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(7, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        7,
                                                                        INT64_C(
                                                                            0)),
                                                                    answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hangup(6), answer::did(true)),
          std::make_pair(op::say(6, "a"), answer::did(false)), std::make_pair(
                                                                   op::hearexactly(
                                                                       5,
                                                                       INT64_C(
                                                                           1)),
                                                                   answer::got(std::make_optional<std::string>(std::string("b")))),
          std::make_pair(op::say(6, ""), answer::did(true)),
          std::make_pair(op::hangup(8), answer::did(true)), std::make_pair(
                                                                op::say(
                                                                    6,
                                                                    "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                answer::did(
                                                                    false)),
          std::make_pair(op::say(5, "a"), answer::did(true)),
          std::make_pair(op::say(7, "bcd"), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(5), answer::did(true)),
          std::make_pair(op::finish(5), answer::did(true)),
          std::make_pair(op::limit(9, INT64_C(0)), answer::did(true)),
          std::make_pair(
              op::hearexactly(9, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hangup(5), answer::did(true)),
          std::make_pair(op::say(5, ""), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     5,
                                                                     INT64_C(4)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::hearexactly(5, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(8, "bcd"), answer::did(false)),
          std::make_pair(op::say(7, "efghij"), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     8,
                                                                     INT64_C(4)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::finish(7), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    10,
                                                                    INT64_C(4)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(
              op::say(
                  7,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(
              op::hear(7, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::say(
                  8,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::say(6, "a"), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(8, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hearall(10, INT64_C(4)),
                                                                     answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::say(7, "a"), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::limit(8, INT64_C(30)), answer::did(false)),
          std::make_pair(op::hearexactly(10, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(9, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearexactly(8, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::finish(11), answer::did(true)), std::make_pair(
                                                                 op::hear(
                                                                     8,
                                                                     INT64_C(1)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::hear(8, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(7, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hear(10, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearall(11, INT64_C(5000)),
                         answer::got(std::make_optional<std::string>(
                             std::string("bcdbcdefghij")))),
          std::make_pair(
              op::hear(11, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hangup(11), answer::did(true)),
          std::make_pair(op::say(7, "efghij"), answer::did(false)),
          std::make_pair(op::finish(7), answer::did(true)),
          std::make_pair(op::hear(11, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(7, "bcd"), answer::did(false)),
          std::make_pair(op::say(8, "a"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::say(8, "a"), answer::did(false)),
          std::make_pair(op::hear(8, INT64_C(0)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hangup(7), answer::did(true)),
          std::make_pair(op::hearexactly(7, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(8, "a"), answer::did(false)),
          std::make_pair(op::hear(11, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(8, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::hearexactly(8, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(8, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearall(8, INT64_C(5000)),
                         answer::got(std::optional<std::string>()))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(0, "bcd"), answer::did(true)),
          std::make_pair(op::limit(1, INT64_C(30)), answer::did(true)),
          std::make_pair(op::hearall(1, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearall(1, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(0, "bcd"), answer::did(false)),
          std::make_pair(op::limit(0, INT64_C(30)), answer::did(true)),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hear(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::stop(0), answer::did(true)),
          std::make_pair(op::say(0, "a"), answer::did(false)),
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    1,
                                                                    INT64_C(2)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(
              op::hear(1, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::say(
                  0,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::finish(1), answer::did(true)),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)), std::make_pair(
                                                                   op::hearexactly(
                                                                       0,
                                                                       INT64_C(
                                                                           2)),
                                                                   answer::got(
                                                                       std::optional<
                                                                           std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::say(
                  0,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::say(0, ""), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     0,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::say(
                  0,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(1, "a"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::say(0, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hearexactly(0, INT64_C(3)),
                                                                     answer::got(std::optional<std::string>())),
          std::make_pair(op::say(1, "a"), answer::did(false)),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::say(1, "bcd"), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::hearexactly(
                                                                      0,
                                                                      INT64_C(3)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::finish(0), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    0,
                                                                    INT64_C(4)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::say(1, ""), answer::did(true)),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::hearexactly(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::say(
                  1,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::finish(1), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::say(
                                                                      1,
                                                                      "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                  answer::did(
                                                                      false)),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::say(0, "a"), answer::did(false)),
          std::make_pair(op::say(0, "a"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false)), std::make_pair(
                                                                   op::hearexactly(
                                                                       1,
                                                                       INT64_C(
                                                                           1)),
                                                                   answer::got(
                                                                       std::optional<
                                                                           std::string>())),
          std::make_pair(
              op::hearexactly(1, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(0, "a"), answer::did(false)),
          std::make_pair(op::hearexactly(1, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(false)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::finish(1), answer::did(true)),
          std::make_pair(
              op::hear(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::say(
                  1,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(
              op::say(
                  0,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::hearexactly(0, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(1, "efghij"), answer::did(false)),
          std::make_pair(op::connect_(0), answer::did(false))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::hangup(1), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    1,
                                                                    INT64_C(0)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(
              op::hearall(0, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hear(0, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::finish(0), answer::did(true)), std::make_pair(
                                                                op::hearexactly(
                                                                    0,
                                                                    INT64_C(1)),
                                                                answer::got(
                                                                    std::optional<
                                                                        std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearall(0, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearall(0, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(0, "a"), answer::did(false)),
          std::make_pair(op::limit(2, INT64_C(30)), answer::did(true)),
          std::make_pair(op::say(2, ""), answer::did(true)),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::say(0, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hearall(0, INT64_C(4)),
                                                                     answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, ""), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     1,
                                                                     INT64_C(3)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::hearexactly(0, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(0, "bcd"), answer::did(false)), std::make_pair(
                                                                     op::hear(1, INT64_C(2)),
                                                                     answer::got(std::optional<std::string>())),
          std::make_pair(op::hear(1, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(2, "bcd"), answer::did(true)),
          std::make_pair(op::finish(4), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)), std::make_pair(
                                                                  op::hear(
                                                                      1,
                                                                      INT64_C(4)),
                                                                  answer::got(
                                                                      std::optional<
                                                                          std::string>())),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(6, "a"), answer::did(true)),
          std::make_pair(op::say(4, "bcd"), answer::did(false)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(9, "bcd"), answer::did(true)),
          std::make_pair(op::say(9, "a"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::limit(10, INT64_C(30)), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(12, "a"), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(14, "bcd"), answer::did(true)),
          std::make_pair(op::say(10, "a"), answer::did(true)),
          std::make_pair(op::finish(12), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     14,
                                                                     INT64_C(1)),
                                                                 answer::got(std::make_optional<std::string>(std::string("b")))),
          std::make_pair(
              op::say(
                  11,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(true)),
          std::make_pair(
              op::hear(10, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(13, "a"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::say(11, "bcd"), answer::did(true)),
          std::make_pair(op::say(11, "bcd"), answer::did(true)),
          std::make_pair(op::say(12, "a"), answer::did(false)),
          std::make_pair(op::hangup(12), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     18,
                                                                     INT64_C(4)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(16), answer::did(true)), std::make_pair(
                                                                 op::say(
                                                                     19,
                                                                     "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                 answer::did(
                                                                     true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::say(21, "bcd"), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::hangup(21), answer::did(true)),
          std::make_pair(op::say(21, "efghij"), answer::did(false)),
          std::make_pair(
              op::hearexactly(23, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(20, ""), answer::did(true)),
          std::make_pair(op::say(24, ""), answer::did(true)),
          std::make_pair(op::hangup(22), answer::did(true)),
          std::make_pair(op::hearexactly(22, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(24), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::hearall(22, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(21, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::say(
                  24,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false))}),
      List::list<std::pair<op, answer>>::of({
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::limit(0, INT64_C(0)), answer::did(true)),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::connect_(0), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(true)),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(1, "bcd"), answer::did(true)),
          std::make_pair(op::say(2, "bcd"), answer::did(true)), std::make_pair(
                                                                    op::hearexactly(
                                                                        0,
                                                                        INT64_C(
                                                                            2)),
                                                                    answer::got(std::make_optional<std::string>(std::string("bc")))),
          std::make_pair(
              op::hearexactly(3, INT64_C(3)),
              answer::got(std::make_optional<std::string>(std::string("bcd")))),
          std::make_pair(
              op::hearall(1, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearall(1, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::say(
                  0,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(op::say(0, "bcd"), answer::did(false)),
          std::make_pair(op::limit(2, INT64_C(30)), answer::did(true)),
          std::make_pair(op::hangup(2), answer::did(true)), std::make_pair(
                                                                op::say(
                                                                    0,
                                                                    "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                answer::did(
                                                                    false)),
          std::make_pair(op::finish(2), answer::did(true)),
          std::make_pair(op::say(2, "a"), answer::did(false)),
          std::make_pair(op::limit(0, INT64_C(0)), answer::did(true)),
          std::make_pair(op::hangup(1), answer::did(true)),
          std::make_pair(op::say(0, "efghij"), answer::did(false)),
          std::make_pair(op::hearexactly(0, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::say(
                  2,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(
              op::hearall(0, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, ""), answer::did(true)), std::make_pair(
                                                                 op::say(
                                                                     0,
                                                                     "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                 answer::did(
                                                                     false)),
          std::make_pair(
              op::hearall(0, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(3, ""), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     0,
                                                                     INT64_C(0)),
                                                                 answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(0, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearall(0, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(0, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(3, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::stop(0), answer::did(true)), std::make_pair(
                                                              op::hearall(
                                                                  2,
                                                                  INT64_C(4)),
                                                              answer::got(
                                                                  std::optional<
                                                                      std::string>())),
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::finish(2), answer::did(true)),
          std::make_pair(op::say(1, ""), answer::did(true)),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::stop(1), answer::did(true)), std::make_pair(
                                                              op::hearall(
                                                                  2,
                                                                  INT64_C(4)),
                                                              answer::got(
                                                                  std::optional<
                                                                      std::string>())),
          std::make_pair(op::hearexactly(1, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::hearexactly(1, INT64_C(4)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(1), answer::did(true)), std::make_pair(
                                                                op::hear(
                                                                    0,
                                                                    INT64_C(3)),
                                                                answer::got(std::make_optional<
                                                                    std::string>(
                                                                    std::string(
                                                                        "")))),
          std::make_pair(op::hearall(2, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hear(0, INT64_C(2)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearall(1, INT64_C(5000)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::say(0, "bcd"), answer::did(false)),
          std::make_pair(op::listen_(), answer::did(true)),
          std::make_pair(op::accept_(1), answer::did(false)),
          std::make_pair(op::limit(1, INT64_C(0)), answer::did(false)),
          std::make_pair(op::hearexactly(2, INT64_C(1)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(op::say(2, "bcd"), answer::did(false)),
          std::make_pair(op::say(2, "a"), answer::did(false)), std::make_pair(
                                                                   op::hearexactly(
                                                                       2,
                                                                       INT64_C(
                                                                           0)),
                                                                   answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(0), answer::did(false)), std::make_pair(
                                                                  op::say(
                                                                      1,
                                                                      "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
                                                                  answer::did(
                                                                      false)),
          std::make_pair(
              op::hear(0, INT64_C(1)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(0, "bcd"), answer::did(false)),
          std::make_pair(op::say(1, ""), answer::did(true)), std::make_pair(
                                                                 op::hearexactly(
                                                                     3,
                                                                     INT64_C(2)),
                                                                 answer::got(
                                                                     std::optional<
                                                                         std::string>())),
          std::make_pair(op::limit(1, INT64_C(30)), answer::did(false)),
          std::make_pair(
              op::hearall(0, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearall(0, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::finish(0), answer::did(true)),
          std::make_pair(op::hearexactly(0, INT64_C(2)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::say(3, ""), answer::did(true)),
          std::make_pair(op::hearexactly(2, INT64_C(3)),
                         answer::got(std::optional<std::string>())),
          std::make_pair(
              op::hearexactly(3, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearall(0, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::hearall(0, INT64_C(4)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::accept_(0), answer::did(false)),
          std::make_pair(op::connect_(2), answer::did(true)),
          std::make_pair(
              op::hear(0, INT64_C(0)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(
              op::say(
                  2,
                  "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"),
              answer::did(false)),
          std::make_pair(
              op::hearall(3, INT64_C(5000)),
              answer::got(std::make_optional<std::string>(std::string("")))),
          std::make_pair(op::hearexactly(2, INT64_C(4)),
                         answer::got(std::optional<std::string>()))})});
  /// The number of the first operation that answers otherwise than the model,
  /// if one does.
  static std::optional<uint64_t>
  replay_from(const List::list<std::pair<op, answer>> &l, const handles &h,
              uint64_t n);
  static std::optional<uint64_t> replay(uint64_t i);
  static inline const uint64_t script_count = scripts.length();
  /// Send a request, and answer with all that comes back.
  static std::optional<std::string> ask(const std::string &host, int64_t port,
                                        const std::string &request);
};

struct Scripts {
  static inline const uint64_t script_count = NetModelTest::script_count;
  static std::optional<uint64_t> replay(uint64_t i);
  static std::optional<std::string> ask(const std::string &host, int64_t port,
                                        const std::string &request);
};

template <typename A>
A ListDef::nth(uint64_t n, const List::list<A> &l, A default_) {
  const List::list<A> *cur_l = &l;
  while (n != 0) {
    if (std::holds_alternative<typename List::list<A>::Nil>(cur_l->v())) {
      return default_;
    }
    const auto &[_, l_] = std::get<typename List::list<A>::Cons>(cur_l->v());
    cur_l = l_.get();
    --n;
  }
  if (std::holds_alternative<typename List::list<A>::Nil>(cur_l->v())) {
    return default_;
  }
  const auto &[x, _] = std::get<typename List::list<A>::Cons>(cur_l->v());
  return x;
}

template <typename A>
std::optional<A> List::nth_error(const List::list<A> &l, uint64_t n) {
  const List::list<A> *cur_l = &l;
  while (n != 0) {
    if (std::holds_alternative<typename List::list<A>::Nil>(cur_l->v())) {
      return std::optional<A>();
    }
    const auto &[_, l_] = std::get<typename List::list<A>::Cons>(cur_l->v());
    --n;
    cur_l = l_.get();
  }
  if (std::holds_alternative<typename List::list<A>::Nil>(cur_l->v())) {
    return std::optional<A>();
  }
  const auto &[x, _] = std::get<typename List::list<A>::Cons>(cur_l->v());
  return std::make_optional<A>(x);
}
