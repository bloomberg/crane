#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

/// Polymorphic lists and some operations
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

  List<A> rev() const {
    const List<A> *_self = this;

    // Explicit stack for the non-tail recursion of rev.
    struct _call {
      const List<A> *_self;
    };

    struct _after_rev {
      A x;
    };

    using _frame = std::variant<_call, _after_rev>;
    List<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = List<A>::nil();
        } else {
          const auto &[x, l_] = std::get<typename List<A>::Cons>(_sv.v());
          _stack.emplace_back(_after_rev{x});
          _stack.emplace_back(_call{l_.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_rev>(_popped));
        _stack.pop_back();
        _result = _result.app(List<A>::cons(x, List<A>::nil()));
      }
    }
    return _result;
  }

  /// Concatenation of two lists
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(a, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur = l1.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct ToString {
  template <typename A, typename B, typename F0, typename F1>
  static std::string pair_to_string(F0 &&p1, F1 &&p2,
                                    const std::pair<A, B> &x) {
    const auto &[a, b] = x;
    return (std::string("(") +
            (p1(a) + (std::string(", ") +
                      (p2(b) + std::string(")")).substr(0, 16777211))
                         .substr(0, 16777211))
                .substr(0, 16777211))
               .substr(0, 16777211);
  }

  template <typename A, typename F0>
    requires std::is_invocable_r_v<std::string, F0 &, const A &>
  static std::string intersperse(F0 &&p, const std::string &sep,
                                 const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return "";
    } else {
      const auto &[z, l_] = std::get<typename List<A>::Cons>(l.v());
      auto &&_sv = *l_;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return (sep + p(z)).substr(0, 16777211);
      } else {
        return (sep +
                (p(z) + intersperse<A>(p, sep, *l_)).substr(0,
                                                            16777211))
                   .substr(0, 16777211);
      }
    }
  }

  template <typename A, typename F0>
    requires std::is_invocable_r_v<std::string, F0 &, const A &>
  static std::string list_to_string(F0 &&p, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return "[]";
    } else {
      const auto &[y, l_] = std::get<typename List<A>::Cons>(l.v());
      auto &&_sv = *l_;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return (std::string("[") +
                (p(y) + std::string("]")).substr(0, 16777211))
                   .substr(0, 16777211);
      } else {
        return (std::string("[") + (p(y) + (intersperse<A>(p, "; ", *l_) +
                                            std::string("]"))
                                               .substr(0, 16777211))
                                       .substr(0, 16777211))
                   .substr(0, 16777211);
      }
    }
  }
};

struct Tokenizer {
  static std::pair<std::optional<std::basic_string_view<char>>,
                   std::basic_string_view<char>>
  next_token(std::basic_string_view<char> input,
             std::basic_string_view<char> soft,
             std::basic_string_view<char> hard);
  static List<std::basic_string_view<char>>
  list_tokens(const std::basic_string_view<char> &input,
              std::basic_string_view<char> soft,
              std::basic_string_view<char> hard);

  template <typename A> static std::vector<A> list_to_vec_h(const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return {};
    } else {
      const auto &[a, l_] = std::get<typename List<A>::Cons>(l.v());
      std::vector<A> v = list_to_vec_h<A>(*l_);
      v.push_back(a);
      return v;
    }
  }

  template <typename A> static std::vector<A> list_to_vec(const List<A> &l) {
    return list_to_vec_h<A>(l.rev());
  }

  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<B, F0 &, const A &>
  static std::vector<B> list_to_vec_map_h(F0 &&f, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return {};
    } else {
      const auto &[a, l_] = std::get<typename List<A>::Cons>(l.v());
      std::vector<B> v = list_to_vec_map_h<A, B>(f, *l_);
      v.push_back(f(a));
      return v;
    }
  }

  template <typename A, typename B, typename F0>
  static std::vector<B> list_to_vec_map(F0 &&f, const List<A> &l) {
    return list_to_vec_map_h<A, B>(f, l.rev());
  }
};
