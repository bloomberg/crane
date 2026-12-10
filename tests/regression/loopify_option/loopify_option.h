#pragma once
/// @file

#include "crane_fn.h"
#include "saturating.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct LoopifyOption {
  template <typename A> struct list {
    // TYPES
    struct Nil {};

    struct Cons {
      A a;
      std::shared_ptr<list<A>> l;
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

    static list<A> nil() { return list<A>(Nil{}); }

    static list<A> cons(A a, crane::shared_child_slot<list<A>> l) {
      return list<A>(Cons{std::move(a), l.take()});
    }

    // MANIPULATORS
    ~list() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<list<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->l);
          }
        }
        return nullptr;
      };
      std::shared_ptr<list<A>> _cur = _next(v_mut());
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
  };

  template <typename A, typename P, typename F>
  static P list_rect(P nil0, F &&cons0, const list<A> &l) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const list<A> *l;
    };

    struct _after_list_rect {
      A a;
      std::shared_ptr<list<A>> l0;
    };

    using _frame = std::variant<_call, _after_list_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const list<A> &l = *std::get<_call>(_popped).l;
        _stack.pop_back();
        if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
          _result = nil0;
        } else {
          const auto &[a, l0] = std::get<typename list<A>::Cons>(l.v());
          _stack.emplace_back(_after_list_rect{a, l0});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [a, l0] = std::move(std::get<_after_list_rect>(_popped));
        _stack.pop_back();
        _result = cons0(a, *l0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename P, typename F>
  static P list_rec(P nil0, F &&cons0, const list<A> &l) {
    return list_rect<A, P>(std::move(nil0), cons0, l);
  }

  /// `find_opt p l` returns the first element satisfying @p p, or None.
  template <typename A, typename F>
  static std::optional<A> find_opt(F &&p, const list<A> &l) {
    const list<A> *cur_l = &l;
    while (const auto *c = std::get_if<typename list<A>::Cons>(&cur_l->v())) {
      const auto &[x, xs] = *c;
      if (p(x)) {
        return std::make_optional<A>(x);
      }
      cur_l = xs.get();
    }
    return std::optional<A>();
  }

  /// `last_opt l` returns the last element, or None for empty.
  template <typename A> static std::optional<A> last_opt(const list<A> &l) {
    const list<A> *cur_l = &l;
    while (const auto *c = std::get_if<typename list<A>::Cons>(&cur_l->v())) {
      const auto &[x, xs] = *c;
      if (std::holds_alternative<typename list<A>::Nil>(xs->v())) {
        return std::make_optional<A>(x);
      }
      cur_l = xs.get();
    }
    return std::optional<A>();
  }

  /// `nth_opt n l` returns the nth element, or None for out of bounds.
  template <typename A>
  static std::optional<A> nth_opt(uint64_t n, const list<A> &l) {
    const list<A> *cur_l = &l;
    while (const auto *c = std::get_if<typename list<A>::Cons>(&cur_l->v())) {
      const auto &[x, xs] = *c;
      if (n == 0) {
        return std::make_optional<A>(x);
      }
      cur_l = xs.get();
      n = crane::saturating_sub(n, UINT64_C(1));
    }
    return std::optional<A>();
  }

  /// `lookup_opt key l` looks up key in an association list.
  static std::optional<uint64_t>
  lookup_opt(uint64_t key, const list<std::pair<uint64_t, uint64_t>> &l);

  /// `map_opt f l` applies f and keeps only Some results.
  template <typename A, typename B, typename F>
    requires std::is_invocable_r_v<std::optional<B>, F &, const A &>
  static list<B> map_opt(F &&f, const list<A> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<B>> _root{};
    std::shared_ptr<list<B>> *_write = nullptr;
    const list<A> *cur_l = &l;
    while (const auto *c = std::get_if<typename list<A>::Cons>(&cur_l->v())) {
      const auto &[x, xs] = *c;
      auto _cs = f(x);
      if (_cs.has_value()) {
        const B &y = *_cs;
        auto _cell = typename list<B>::Cons(y, nullptr);
        list<B> &_node =
            _write ? *(*_write = std::make_shared<list<B>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename list<B>::Cons>(_node.v_mut()).l;
      }
      cur_l = xs.get();
    }
    auto _value = list<B>::nil();
    (_write ? *(*_write = std::make_shared<list<B>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  /// `find_index p l` returns the index of the first match, or None.
  template <typename A, typename F>
  static std::optional<uint64_t> find_index_aux(F &&p, const list<A> &l,
                                                uint64_t i) {
    const list<A> *cur_l = &l;
    while (const auto *c = std::get_if<typename list<A>::Cons>(&cur_l->v())) {
      const auto &[x, xs] = *c;
      if (p(x)) {
        return std::make_optional<uint64_t>(i);
      }
      ++i;
      cur_l = xs.get();
    }
    return std::optional<uint64_t>();
  }

  template <typename A, typename F>
  static std::optional<uint64_t> find_index(F &&p, const list<A> &l) {
    return find_index_aux<A>(p, l, 0);
  }
};
