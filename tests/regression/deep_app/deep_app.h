#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct DeepApp {
  template <typename A> struct mylist {
    // TYPES
    struct Mynil {};

    struct Mycons {
      A a0;
      std::shared_ptr<mylist<A>> a1;
    };

    using variant_t = std::variant<Mynil, Mycons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mylist() {}

    explicit mylist(Mynil _v) : v_(_v) {}

    explicit mylist(Mycons _v) : v_(std::move(_v)) {}

    static mylist<A> mynil() { return mylist<A>(Mynil{}); }

    static mylist<A> mycons(A a0, crane::shared_child_slot<mylist<A>> a1) {
      return mylist<A>(Mycons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~mylist() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<mylist<A>> {
        if (auto *_alt = std::get_if<Mycons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<mylist<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    mylist(const mylist &) = default;
    mylist &operator=(const mylist &) = default;
    mylist(mylist &&) = default;
    mylist &operator=(mylist &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F1>
  static P mylist_rect(P f, F1 &&f0, const mylist<A> &m) {
    // Explicit stack for the non-tail recursion of mylist_rect.
    struct _call {
      const mylist<A> *m;
    };

    struct _after_mylist_rect {
      A y;
      std::shared_ptr<mylist<A>> m0;
    };

    using _frame = std::variant<_call, _after_mylist_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const mylist<A> &m = *m_ptr;
        if (std::holds_alternative<typename mylist<A>::Mynil>(m.v())) {
          _result = f;
        } else {
          const auto &[y, m0] = std::get<typename mylist<A>::Mycons>(m.v());
          _stack.emplace_back(_after_mylist_rect{y, m0});
          _stack.emplace_back(_call{m0.get()});
        }
      } else {
        auto [y, m0] = std::move(std::get<_after_mylist_rect>(_popped));
        _stack.pop_back();
        _result = f0(y, *m0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename P, typename F1>
  static P mylist_rec(P f, F1 &&f0, const mylist<A> &m) {
    return mylist_rect<A, P>(std::move(f), f0, m);
  }

  /// Tail-recursive builder — loopified.
  static mylist<uint64_t> build(uint64_t n, mylist<uint64_t> acc);

  /// Recursive app — NOT tail-recursive, so loopification won't help unless TMC
  /// kicks in. Even with TMC, the destructor chain for the result is still
  /// deep.
  template <typename A>
  static mylist<A> app(const mylist<A> &l1, mylist<A> l2) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<mylist<A>> _root{};
    std::shared_ptr<mylist<A>> *_write = nullptr;
    const mylist<A> *cur_l1 = &l1;
    while (true) {
      if (std::holds_alternative<typename mylist<A>::Mynil>(cur_l1->v())) {
        auto _value = std::move(l2);
        (_write ? *(*_write = std::make_shared<mylist<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename mylist<A>::Mycons>(cur_l1->v());
        auto _cell = typename mylist<A>::Mycons(x, nullptr);
        mylist<A> &_node =
            _write ? *(*_write = std::make_shared<mylist<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename mylist<A>::Mycons>(_node.v_mut()).a1;
        cur_l1 = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  /// Recursive map — same issue.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<B, F0 &, const A &>
  static mylist<B> map(F0 &&f, const mylist<A> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<mylist<B>> _root{};
    std::shared_ptr<mylist<B>> *_write = nullptr;
    const mylist<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename mylist<A>::Mynil>(cur_l->v())) {
        auto _value = mylist<B>::mynil();
        (_write ? *(*_write = std::make_shared<mylist<B>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename mylist<A>::Mycons>(cur_l->v());
        auto _cell = typename mylist<B>::Mycons(f(x), nullptr);
        mylist<B> &_node =
            _write ? *(*_write = std::make_shared<mylist<B>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename mylist<B>::Mycons>(_node.v_mut()).a1;
        cur_l = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  /// Identity map to force traversal.
  static mylist<uint64_t> map_id(const mylist<uint64_t> &l);
  /// Append two lists.
  static mylist<uint64_t> append_lists(const mylist<uint64_t> &l1,
                                       mylist<uint64_t> l2);
  static uint64_t head_or_zero(const mylist<uint64_t> &l);

  template <typename A> static uint64_t length(const mylist<A> &l) {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const mylist<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename mylist<A>::Mynil>(cur_l->v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, xs] = std::get<typename mylist<A>::Mycons>(cur_l->v());
        ++_pending;
        cur_l = xs.get();
      }
    }
  }
};
