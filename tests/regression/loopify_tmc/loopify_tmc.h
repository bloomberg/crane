#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

/// Tests for Tail Modulo Cons (TMC) loopification optimization. Functions where
/// the recursive call is wrapped in a single constructor should be optimized to
/// use O(1) extra space via destination-passing style.
struct LoopifyTmc {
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

  template <typename A, typename P, typename F1>
  static P list_rect(P f, F1 &&f0, const list<A> &l) {
    // Explicit stack for the non-tail recursion of list_rect.
    struct _call {
      const list<A> *l;
    };

    struct _after_list_rect {
      A y;
      std::shared_ptr<list<A>> l0;
    };

    using _frame = std::variant<_call, _after_list_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<A> &l = *l_ptr;
        if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
          _result = f;
        } else {
          const auto &[y, l0] = std::get<typename list<A>::Cons>(l.v());
          _stack.emplace_back(_after_list_rect{y, l0});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [y, l0] = std::move(std::get<_after_list_rect>(_popped));
        _stack.pop_back();
        _result = f0(y, *l0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename P, typename F1>
  static P list_rec(P f, F1 &&f0, const list<A> &l) {
    return list_rect<A, P>(std::move(f), f0, l);
  }

  /// `app l1 l2` appends two lists. Basic TMC pattern: cons head (app tail l2).
  template <typename A> static list<A> app(const list<A> &l1, list<A> l2) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<A>> _root{};
    std::shared_ptr<list<A>> *_write = nullptr;
    const list<A> *cur_l1 = &l1;
    while (true) {
      if (std::holds_alternative<typename list<A>::Nil>(cur_l1->v())) {
        auto _value = std::move(l2);
        (_write ? *(*_write = std::make_shared<list<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename list<A>::Cons>(cur_l1->v());
        auto _cell = typename list<A>::Cons(x, nullptr);
        list<A> &_node =
            _write ? *(*_write = std::make_shared<list<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename list<A>::Cons>(_node.v_mut()).l;
        cur_l1 = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  /// `map f l` applies f to every element. TMC with element transform.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<B, F0 &, const A &>
  static list<B> map(F0 &&f, const list<A> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<B>> _root{};
    std::shared_ptr<list<B>> *_write = nullptr;
    const list<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename list<A>::Nil>(cur_l->v())) {
        auto _value = list<B>::nil();
        (_write ? *(*_write = std::make_shared<list<B>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename list<A>::Cons>(cur_l->v());
        auto _cell = typename list<B>::Cons(f(x), nullptr);
        list<B> &_node =
            _write ? *(*_write = std::make_shared<list<B>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename list<B>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  /// `filter f l` keeps elements satisfying f. Mixed tail + TMC branches.
  template <typename A, typename F0>
  static list<A> filter(F0 &&f, const list<A> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<A>> _root{};
    std::shared_ptr<list<A>> *_write = nullptr;
    const list<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename list<A>::Nil>(cur_l->v())) {
        auto _value = list<A>::nil();
        (_write ? *(*_write = std::make_shared<list<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename list<A>::Cons>(cur_l->v());
        if (f(x)) {
          auto _cell = typename list<A>::Cons(x, nullptr);
          list<A> &_node =
              _write ? *(*_write = std::make_shared<list<A>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<typename list<A>::Cons>(_node.v_mut()).l;
          cur_l = xs.get();
          continue;
        }
        cur_l = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  /// `snoc l x` appends x at the end. TMC, base case allocates a cell.
  template <typename A> static list<A> snoc(const list<A> &l, const A &x) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<A>> _root{};
    std::shared_ptr<list<A>> *_write = nullptr;
    const list<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename list<A>::Nil>(cur_l->v())) {
        auto _value = list<A>::cons(x, list<A>::nil());
        (_write ? *(*_write = std::make_shared<list<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[h, t] = std::get<typename list<A>::Cons>(cur_l->v());
        auto _cell = typename list<A>::Cons(h, nullptr);
        list<A> &_node =
            _write ? *(*_write = std::make_shared<list<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename list<A>::Cons>(_node.v_mut()).l;
        cur_l = t.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  /// `replicate n x` creates n copies of x. Nat recursion producing list.
  template <typename A> static list<A> replicate(uint64_t n, const A &x) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<A>> _root{};
    std::shared_ptr<list<A>> *_write = nullptr;
    while (n != 0) {
      auto _cell = typename list<A>::Cons(x, nullptr);
      list<A> &_node =
          _write ? *(*_write = std::make_shared<list<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename list<A>::Cons>(_node.v_mut()).l;
      --n;
      continue;
    }
    auto _value = list<A>::nil();
    (_write ? *(*_write = std::make_shared<list<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  /// `range lo hi` creates `lo, lo+1, ..., hi-1`.
  static list<uint64_t> range(uint64_t lo, uint64_t hi);

  /// `zip_with f l1 l2` combines two lists element-wise. Two varying params.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename A, typename B, typename C, typename F0>
    requires std::is_invocable_r_v<C, F0 &, const A &, const B &>
  static list<C> zip_with(F0 &&f, const list<A> &l1, const list<B> &l2) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<C>> _root{};
    std::shared_ptr<list<C>> *_write = nullptr;
    const list<B> *cur_l2 = &l2;
    const list<A> *cur_l1 = &l1;
    while (true) {
      if (std::holds_alternative<typename list<A>::Nil>(cur_l1->v())) {
        auto _value = list<C>::nil();
        (_write ? *(*_write = std::make_shared<list<C>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename list<A>::Cons>(cur_l1->v());
        if (std::holds_alternative<typename list<B>::Nil>(cur_l2->v())) {
          auto _value = list<C>::nil();
          (_write ? *(*_write = std::make_shared<list<C>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[y, ys] = std::get<typename list<B>::Cons>(cur_l2->v());
          auto _cell = typename list<C>::Cons(f(x, y), nullptr);
          list<C> &_node =
              _write ? *(*_write = std::make_shared<list<C>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<typename list<C>::Cons>(_node.v_mut()).l;
          cur_l2 = ys.get();
          cur_l1 = xs.get();
          continue;
        }
      }
    }
    return std::move(*_root);
  }

  /// `prefix_sums acc l` computes running prefix sums.
  static list<uint64_t> prefix_sums(uint64_t acc, const list<uint64_t> &l);

  /// `stutter l` duplicates each element: `1,2` -\> `1,1,2,2`. Nested TMC.
  template <typename A> static list<A> stutter(const list<A> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<A>> _root{};
    std::shared_ptr<list<A>> *_write = nullptr;
    const list<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename list<A>::Nil>(cur_l->v())) {
        auto _value = list<A>::nil();
        (_write ? *(*_write = std::make_shared<list<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename list<A>::Cons>(cur_l->v());
        auto _cell = typename list<A>::Cons(
            x, std::make_shared<list<A>>(typename list<A>::Cons(x, nullptr)));
        list<A> &_node =
            _write ? *(*_write = std::make_shared<list<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write =
            &std::get<typename list<A>::Cons>(
                std::get<typename list<A>::Cons>(_node.v_mut()).l->v_mut())
                .l;
        cur_l = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};
