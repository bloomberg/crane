#pragma once
/// @file

#include "crane_fn.h"
#include "saturating.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  /// An alternative tail-recursive definition for reverse.
  List<A> rev_append(List<A> l_) const {
    const List<A> *cur = this;
    List<A> cur_l_ = std::move(l_);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      cur = l0.get();
      cur_l_ = List<A>::cons(a, std::move(cur_l_));
    }
    return cur_l_;
  }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct ListDef {
  template <typename A> static List<A> repeat(const A &x, uint64_t n);
};

struct ResultBindTail {
  template <typename A> struct result {
    // TYPES
    struct Ok {
      A a0;
    };

    struct Err {
      uint64_t a0;
    };

    using variant_t = std::variant<Ok, Err>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    result() {}

    explicit result(Ok _v) : v_(std::move(_v)) {}

    explicit result(Err _v) : v_(std::move(_v)) {}

    static result<A> ok(A a0) { return result<A>(Ok{std::move(a0)}); }

    static result<A> err(uint64_t a0) { return result<A>(Err{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const A &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &>
  static P result_rect(F &&ok, G &&err, const result<A> &r) {
    if (std::holds_alternative<typename result<A>::Ok>(r.v())) {
      const auto &[a] = std::get<typename result<A>::Ok>(r.v());
      return ok(a);
    } else {
      const auto &[n] = std::get<typename result<A>::Err>(r.v());
      return err(n);
    }
  }

  template <typename A, typename P, typename F, typename G>
  static P result_rec(F &&ok, G &&err, const result<A> &r) {
    return result_rect<A, P>(ok, err, r);
  }

  template <typename A, typename B, typename F>
    requires std::is_invocable_r_v<result<B>, F &, const A &>
  static result<B> bind(const result<A> &r, F &&f) {
    if (std::holds_alternative<typename result<A>::Ok>(r.v())) {
      const auto &[a] = std::get<typename result<A>::Ok>(r.v());
      return f(a);
    } else {
      const auto &[e] = std::get<typename result<A>::Err>(r.v());
      return result<B>::err(e);
    }
  }

  static result<std::pair<uint64_t, uint64_t>> row_of(uint64_t n);
  static result<uint64_t> checked(uint64_t n);
  static result<std::pair<List<uint64_t>, List<uint64_t>>>
  rows_bind(const List<uint64_t> &rows, const List<uint64_t> &as_,
            const List<uint64_t> &bs);
  static result<uint64_t> sum_bind(const List<uint64_t> &rows, uint64_t acc);
  static uint64_t
  firsts(const result<std::pair<List<uint64_t>, List<uint64_t>>> &r);
  static uint64_t value(const result<uint64_t> &r);
  static uint64_t rows_run(uint64_t n, uint64_t x);
  static uint64_t sum_run(uint64_t n, uint64_t x);
};

template <typename A> List<A> ListDef::repeat(const A &x, uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<A>> _root{};
  std::shared_ptr<List<A>> *_write = nullptr;
  while (n != 0) {
    auto _cell = typename List<A>::Cons(x, nullptr);
    List<A> &_node =
        _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
    --n;
  }
  auto _value = List<A>::nil();
  (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
