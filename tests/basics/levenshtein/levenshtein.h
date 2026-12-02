#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

enum class Bool_;
enum class Sumbool;

struct Bool {
  static Sumbool bool_dec(Bool_ b1, Bool_ b2);
};

/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool_ { TRUE_, FALSE_ };

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in nat can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`
struct Nat {
  // TYPES
  struct O {};

  struct S {
    std::shared_ptr<Nat> a0;
  };

  using variant_t = std::variant<O, S>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Nat() {}

  explicit Nat(O _v) : v_(_v) {}

  explicit Nat(S _v) : v_(std::move(_v)) {}

  static Nat o() { return Nat(O{}); }

  static Nat s(crane::shared_child_slot<Nat> a0) { return Nat(S{a0.take()}); }

  // MANIPULATORS
  ~Nat() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat> {
      if (auto *_alt = std::get_if<S>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Nat> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Nat(const Nat &) = default;
  Nat &operator=(const Nat &) = default;
  Nat(Nat &&) = default;
  Nat &operator=(Nat &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  Bool_ leb(const Nat &m) const {
    // Tail recursion as a loop.
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        return Bool_::TRUE_;
      } else {
        const auto &[n_] = std::get<Nat::S>(_sv.v());
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return Bool_::FALSE_;
        } else {
          const auto &[m_] = std::get<Nat::S>(cur_m->v());
          cur = n_.get();
          cur_m = m_.get();
        }
      }
    }
  }
};

/// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
/// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
template <typename A, typename P> struct SigT {
  // DATA
  A x;
  P a1;

  // ACCESSORS
  SigT<A, P> clone() const { return {x, a1}; }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }

  A projT1() const {
    const auto &[a, _] = *this;
    return a;
  }
};

/// sumbool is a boolean type equipped with the justification of their value
enum class Sumbool { LEFT, RIGHT };

/// Definition of ascii character as a 8 bits constructor
struct Ascii {
  // DATA
  Bool_ a0;
  Bool_ a1;
  Bool_ a2;
  Bool_ a3;
  Bool_ a4;
  Bool_ a5;
  Bool_ a6;
  Bool_ a7;

  // ACCESSORS
  Ascii clone() const { return {a0, a1, a2, a3, a4, a5, a6, a7}; }

  // CREATORS
  static Ascii ascii0(Bool_ a0, Bool_ a1, Bool_ a2, Bool_ a3, Bool_ a4,
                      Bool_ a5, Bool_ a6, Bool_ a7) {
    return {a0, a1, a2, a3, a4, a5, a6, a7};
  }

  /// Definition of a decidable function that is effective
  Sumbool ascii_dec(const Ascii &b) const;
};

/// Implementation of string as list of ascii characters
struct String {
  // TYPES
  struct EmptyString {};

  struct String0 {
    Ascii a0;
    std::shared_ptr<String> a1;
  };

  using variant_t = std::variant<EmptyString, String0>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  String() {}

  explicit String(EmptyString _v) : v_(_v) {}

  explicit String(String0 _v) : v_(std::move(_v)) {}

  static String emptystring() { return String(EmptyString{}); }

  static String string0(Ascii a0, crane::shared_child_slot<String> a1) {
    return String(String0{std::move(a0), a1.take()});
  }

  // MANIPULATORS
  ~String() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<String> {
      if (auto *_alt = std::get_if<String0>(&_v)) {
        if (_alt->a1 && _alt->a1.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a1);
        }
      }
      return nullptr;
    };
    std::shared_ptr<String> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  String(const String &) = default;
  String &operator=(const String &) = default;
  String(String &&) = default;
  String &operator=(String &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  String append(String s2) const;

  /// Length
  Nat length() const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const String *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<String::EmptyString>(_sv.v())) {
        auto _value = Nat::o();
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[_, s_] = std::get<String::String0>(_sv.v());
        auto _cell = Nat::S(nullptr);
        Nat &_node =
            _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<Nat::S>(_node.v_mut()).a0;
        cur = s_.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct Levenshtein {
  struct edit {
    // TYPES
    struct Insertion {
      Ascii a;
      String s;
    };

    struct Deletion {
      Ascii a;
      String s;
    };

    struct Update {
      Ascii a;
      Ascii a_1;
      String neq;
    };

    using variant_t = std::variant<Insertion, Deletion, Update>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    edit() {}

    explicit edit(Insertion _v) : v_(std::move(_v)) {}

    explicit edit(Deletion _v) : v_(std::move(_v)) {}

    explicit edit(Update _v) : v_(std::move(_v)) {}

    static edit insertion(Ascii a, String s) {
      return edit(Insertion{std::move(a), std::move(s)});
    }

    static edit deletion(Ascii a, String s) {
      return edit(Deletion{std::move(a), std::move(s)});
    }

    static edit update(Ascii a, Ascii a_1, String neq) {
      return edit(Update{std::move(a), std::move(a_1), std::move(neq)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F0, typename F1, typename F2>
    P edit_rec(F0 &&f, F1 &&f0, F2 &&f1, const String &_x,
               const String &_x0) const {
      return this->template edit_rect<P>(f, f0, f1, _x, _x0);
    }

    template <typename P, typename F0, typename F1, typename F2>
      requires std::is_invocable_r_v<P, F0 &, const Ascii &, const String &> &&
               std::is_invocable_r_v<P, F1 &, const Ascii &, const String &> &&
               std::is_invocable_r_v<P, F2 &, const Ascii &, const Ascii &,
                                     const String &>
    P edit_rect(F0 &&f, F1 &&f0, F2 &&f1, const String &,
                const String &) const {
      if (std::holds_alternative<edit::Insertion>(this->v())) {
        const auto &[a, s] = std::get<edit::Insertion>(this->v());
        return f(a, s);
      } else if (std::holds_alternative<edit::Deletion>(this->v())) {
        const auto &[a, s] = std::get<edit::Deletion>(this->v());
        return f0(a, s);
      } else {
        const auto &[a_, a, s] = std::get<edit::Update>(this->v());
        return f1(a_, a, s);
      }
    }
  };

  struct chain {
    // TYPES
    struct Empty {};

    struct Skip {
      Ascii a;
      String s;
      String t;
      Nat n;
      std::shared_ptr<chain> a4;
    };

    struct Change {
      String s;
      String t;
      String u;
      Nat n;
      edit a4;
      std::shared_ptr<chain> a5;
    };

    using variant_t = std::variant<Empty, Skip, Change>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    chain() {}

    explicit chain(Empty _v) : v_(_v) {}

    explicit chain(Skip _v) : v_(std::move(_v)) {}

    explicit chain(Change _v) : v_(std::move(_v)) {}

    static chain empty() { return chain(Empty{}); }

    static chain skip(Ascii a, String s, String t, Nat n,
                      crane::shared_child_slot<chain> a4) {
      return chain(Skip{std::move(a), std::move(s), std::move(t), std::move(n),
                        a4.take()});
    }

    static chain change(String s, String t, String u, Nat n, edit a4,
                        crane::shared_child_slot<chain> a5) {
      return chain(Change{std::move(s), std::move(t), std::move(u),
                          std::move(n), std::move(a4), a5.take()});
    }

    // MANIPULATORS
    ~chain() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<chain> {
        if (auto *_alt = std::get_if<Skip>(&_v)) {
          if (_alt->a4 && _alt->a4.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a4);
          }
        }
        if (auto *_alt = std::get_if<Change>(&_v)) {
          if (_alt->a5 && _alt->a5.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a5);
          }
        }
        return nullptr;
      };
      std::shared_ptr<chain> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    chain(const chain &) = default;
    chain &operator=(const chain &) = default;
    chain(chain &&) = default;
    chain &operator=(chain &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    chain aux_eq_char(const String &, const String &, const Ascii &,
                      const String &xs, const Ascii &y, const String &ys,
                      const Nat &n) const {
      return chain::skip(y, xs, ys, n, crane::shared_child(this));
    }

    chain aux_update(const String &, const String &, const Ascii &x,
                     const String &xs, const Ascii &y, const String &ys,
                     const Nat &n) const {
      return this->update_chain(x, y, xs, ys, n);
    }

    chain aux_delete(const String &, const String &, const Ascii &x,
                     const String &xs, const Ascii &y, const String &ys,
                     const Nat &n) const {
      return this->delete_chain(x, xs, String::string0(y, ys), n);
    }

    chain aux_insert(const String &, const String &, const Ascii &x,
                     const String &xs, const Ascii &y, const String &ys,
                     const Nat &n) const {
      return this->insert_chain(y, String::string0(x, xs), ys, n);
    }

    chain update_chain(const Ascii &c, const Ascii &c_, const String &s1,
                       const String &s2, const Nat &n) const {
      return chain::change(
          String::string0(c, s1), String::string0(c_, s1),
          String::string0(c_, s2), n, edit::update(c, c_, s1),
          chain::skip(c_, s1, s2, n, crane::shared_child(this)));
    }

    chain delete_chain(const Ascii &c, const String &s1, const String &s2,
                       const Nat &n) const {
      return chain::change(String::string0(c, s1), s1, s2, n,
                           edit::deletion(c, s1), crane::shared_child(this));
    }

    chain insert_chain(const Ascii &c, const String &s1, const String &s2,
                       const Nat &n) const {
      return chain::change(s1, String::string0(c, s1), String::string0(c, s2),
                           n, edit::insertion(c, s1),
                           chain::skip(c, s1, s2, n,
                                       crane::shared_child(this)));
    }

    template <typename P, typename F1, typename F2>
    P chain_rec(P f, F1 &&f0, F2 &&f1, const String &_x, const String &_x0,
                const Nat &_x1) const {
      return this->template chain_rect<P>(std::move(f), f0, f1, _x, _x0, _x1);
    }

    template <typename P, typename F1, typename F2>
    P chain_rect(P f, F1 &&f0, F2 &&f1, const String &_x, const String &_x0,
                 const Nat &_x1) const {
      const chain *_self = this;

      // Explicit stack for the non-tail recursion of chain_rect.
      struct _call {
        const chain *_self;
        const String *_x;
        const String *_x0;
        const Nat *_x1;
      };

      struct _after_chain_rect {
        Ascii a;
        String s;
        String t;
        Nat n;
        std::shared_ptr<chain> c0;
      };

      struct _after_chain_rect_in_Change {
        String s;
        String t;
        String u;
        Nat n;
        edit e;
        std::shared_ptr<chain> c0;
      };

      using _frame =
          std::variant<_call, _after_chain_rect, _after_chain_rect_in_Change>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, &_x, &_x0, &_x1});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, _x_ptr, _x0_ptr, _x1_ptr] =
              std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const String &_x = *_x_ptr;
          const String &_x0 = *_x0_ptr;
          const Nat &_x1 = *_x1_ptr;
          auto &&_sv = *_self;
          if (std::holds_alternative<chain::Empty>(_sv.v())) {
            _result = f;
          } else if (std::holds_alternative<chain::Skip>(_sv.v())) {
            const auto &[a, s, t, n, c0] = std::get<chain::Skip>(_sv.v());
            _stack.emplace_back(_after_chain_rect{a, s, t, n, c0});
            _stack.emplace_back(_call{c0.get(), &s, &t, &n});
          } else {
            const auto &[s, t, u, n, e, c0] = std::get<chain::Change>(_sv.v());
            _stack.emplace_back(_after_chain_rect_in_Change{s, t, u, n, e, c0});
            _stack.emplace_back(_call{c0.get(), &t, &u, &n});
          }
        } else if (std::holds_alternative<_after_chain_rect>(_popped)) {
          auto [a, s, t, n, c0] =
              std::move(std::get<_after_chain_rect>(_popped));
          _stack.pop_back();
          _result = f0(a, s, t, n, *c0, std::move(_result));
        } else {
          auto [s, t, u, n, e, c0] =
              std::move(std::get<_after_chain_rect_in_Change>(_popped));
          _stack.pop_back();
          _result = f1(s, t, u, n, e, *c0, std::move(_result));
        }
      }
      return _result;
    }
  };

  static chain same_chain(const String &s);
  static chain inserts_chain(const String &s1, String s2);
  static chain inserts_chain_empty(const String &s);
  static chain deletes_chain(const String &s1, String s2);
  static chain deletes_chain_empty(const String &s);
  static chain aux_both_empty(const String &_x, const String &_x0);

  template <typename T, typename F3>
    requires std::is_invocable_r_v<Nat, F3 &, T &>
  static T min3_app(T x, T y, T z, F3 &&f) {
    Nat n1 = f(x);
    Nat n2 = f(y);
    Nat n3 = f(z);
    switch (n1.leb(n2)) {
    case Bool_::TRUE_: {
      switch (n1.leb(std::move(n3))) {
      case Bool_::TRUE_: {
        return x;
      }
      case Bool_::FALSE_: {
        return z;
      }
      default:
        std::unreachable();
      }
      break;
    }
    case Bool_::FALSE_: {
      switch (n2.leb(std::move(n3))) {
      case Bool_::TRUE_: {
        return y;
      }
      case Bool_::FALSE_: {
        return z;
      }
      default:
        std::unreachable();
      }
      break;
    }
    default:
      std::unreachable();
    }
  }

  static SigT<Nat, chain> levenshtein_chain(String s, const String &x);
  static Nat levenshtein_computed(String s, const String &t);
  static Nat levenshtein(String s, const String &t);
};

inline Sumbool Ascii::ascii_dec(const Ascii &b) const {
  const auto &[b0, b1, b2, b3, b4, b5, b6, b7] = *this;
  const auto &[b8, b9, b10, b11, b12, b13, b14, b15] = b;
  switch (Bool::bool_dec(b0, b8)) {
  case Sumbool::LEFT: {
    switch (Bool::bool_dec(b1, b9)) {
    case Sumbool::LEFT: {
      switch (Bool::bool_dec(b2, b10)) {
      case Sumbool::LEFT: {
        switch (Bool::bool_dec(b3, b11)) {
        case Sumbool::LEFT: {
          switch (Bool::bool_dec(b4, b12)) {
          case Sumbool::LEFT: {
            switch (Bool::bool_dec(b5, b13)) {
            case Sumbool::LEFT: {
              switch (Bool::bool_dec(b6, b14)) {
              case Sumbool::LEFT: {
                switch (Bool::bool_dec(b7, b15)) {
                case Sumbool::LEFT: {
                  return Sumbool::LEFT;
                }
                case Sumbool::RIGHT: {
                  return Sumbool::RIGHT;
                }
                default:
                  std::unreachable();
                }
                break;
              }
              case Sumbool::RIGHT: {
                return Sumbool::RIGHT;
              }
              default:
                std::unreachable();
              }
              break;
            }
            case Sumbool::RIGHT: {
              return Sumbool::RIGHT;
            }
            default:
              std::unreachable();
            }
            break;
          }
          case Sumbool::RIGHT: {
            return Sumbool::RIGHT;
          }
          default:
            std::unreachable();
          }
          break;
        }
        case Sumbool::RIGHT: {
          return Sumbool::RIGHT;
        }
        default:
          std::unreachable();
        }
        break;
      }
      case Sumbool::RIGHT: {
        return Sumbool::RIGHT;
      }
      default:
        std::unreachable();
      }
      break;
    }
    case Sumbool::RIGHT: {
      return Sumbool::RIGHT;
    }
    default:
      std::unreachable();
    }
    break;
  }
  case Sumbool::RIGHT: {
    return Sumbool::RIGHT;
  }
  default:
    std::unreachable();
  }
}

inline String String::append(String s2) const {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<String> _root{};
  std::shared_ptr<String> *_write = nullptr;
  const String *cur = this;
  while (true) {
    auto &&_sv = *cur;
    if (std::holds_alternative<String::EmptyString>(_sv.v())) {
      auto _value = std::move(s2);
      (_write ? *(*_write = std::make_shared<String>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[c, s1_] = std::get<String::String0>(_sv.v());
      auto _cell = String::String0(c, nullptr);
      String &_node =
          _write ? *(*_write = std::make_shared<String>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<String::String0>(_node.v_mut()).a1;
      cur = s1_.get();
      continue;
    }
  }
  return std::move(*_root);
}
