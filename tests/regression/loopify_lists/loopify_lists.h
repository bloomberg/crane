#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

/// Consolidated UNIQUE list operations - no stdlib duplicates. Tests
/// loopification on domain-specific list algorithms.
struct LoopifyLists {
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

    template <typename CraneU>
    list(const list<CraneU> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename list<CraneU>::Nil>(_other.v())) {
              return Nil{};
            } else {
              const auto &[a, l] =
                  std::get<typename list<CraneU>::Cons>(_other.v());
              return Cons{
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const CraneU &>) {
                      return crane_convert<A>(a);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  l ? std::make_shared<list<A>>(crane_convert<list<A>>(*l))
                    : nullptr};
            }
          }()) {}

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

  /// `stutter l` duplicates each element: `1,2` -\> `1,1,2,2`.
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

  /// `snoc l x` appends x at the end (reverse cons).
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

  /// `intersperse sep l` inserts separator between elements.
  template <typename A>
  static list<A> intersperse(const A &sep, const list<A> &l) {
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
        auto &&_sv = *xs;
        if (std::holds_alternative<typename list<A>::Nil>(_sv.v())) {
          auto _value = list<A>::cons(x, list<A>::nil());
          (_write ? *(*_write = std::make_shared<list<A>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          auto _cell = typename list<A>::Cons(
              x,
              std::make_shared<list<A>>(typename list<A>::Cons(sep, nullptr)));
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
    }
    return std::move(*_root);
  }

  /// `replicate n x` creates n copies of x.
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

  /// `replicate_list n l` repeats list l n times.
  template <typename A>
  static list<A> replicate_list(uint64_t n, const list<A> &l) {
    // Explicit stack for the non-tail recursion of replicate_list.
    struct _call {
      uint64_t n;
    };

    struct _after_replicate_list {};

    using _frame = std::variant<_call, _after_replicate_list>;
    list<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{n});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [n] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        auto app = [&](const list<A> &l1, list<A> l2) -> list<A> {
          // Explicit stack for the non-tail recursion of app.
          struct _call {
            const list<A> *l1;
          };

          struct _after_app {
            A x;
          };

          using _frame = std::variant<_call, _after_app>;
          list<A> _result{};
          crane::small_vector<_frame> _stack;
          _stack.emplace_back(_call{&l1});
          while (!_stack.empty()) {
            _frame &_popped = _stack.back();
            if (std::holds_alternative<_call>(_popped)) {
              auto [l1_ptr] = std::move(std::get<_call>(_popped));
              _stack.pop_back();
              const list<A> &l1 = *l1_ptr;
              if (std::holds_alternative<typename list<A>::Nil>(l1.v())) {
                _result = l2;
              } else {
                const auto &[x, xs] = std::get<typename list<A>::Cons>(l1.v());
                _stack.emplace_back(_after_app{x});
                _stack.emplace_back(_call{xs.get()});
              }
            } else {
              auto [x] = std::move(std::get<_after_app>(_popped));
              _stack.pop_back();
              _result = list<A>::cons(std::move(x), std::move(_result));
            }
          }
          return _result;
        };
        if (n == 0) {
          _result = list<A>::nil();
        } else {
          uint64_t m = n - 1;
          _stack.emplace_back(_after_replicate_list{});
          _stack.emplace_back(_call{m});
        }
      } else {
        _stack.pop_back();
        auto app = [&](const list<A> &l1, list<A> l2) -> list<A> {
          // Explicit stack for the non-tail recursion of app.
          struct _call {
            const list<A> *l1;
          };

          struct _after_app {
            A x;
          };

          using _frame = std::variant<_call, _after_app>;
          list<A> _result{};
          crane::small_vector<_frame> _stack;
          _stack.emplace_back(_call{&l1});
          while (!_stack.empty()) {
            _frame &_popped = _stack.back();
            if (std::holds_alternative<_call>(_popped)) {
              auto [l1_ptr] = std::move(std::get<_call>(_popped));
              _stack.pop_back();
              const list<A> &l1 = *l1_ptr;
              if (std::holds_alternative<typename list<A>::Nil>(l1.v())) {
                _result = l2;
              } else {
                const auto &[x, xs] = std::get<typename list<A>::Cons>(l1.v());
                _stack.emplace_back(_after_app{x});
                _stack.emplace_back(_call{xs.get()});
              }
            } else {
              auto [x] = std::move(std::get<_after_app>(_popped));
              _stack.pop_back();
              _result = list<A>::cons(std::move(x), std::move(_result));
            }
          }
          return _result;
        };
        _result = app(l, std::move(_result));
      }
    }
    return _result;
  }

  /// `init_list n f` generates `f 0, f 1, ..., f (n-1)`.
  ///
  /// @tparam F1 callable for parameter @p f
  template <typename A, typename F1>
    requires std::is_invocable_r_v<A, F1 &, uint64_t>
  static list<A> init_list(uint64_t n, F1 &&f) {
    uint64_t i = n;

    // Explicit stack for the non-tail recursion of go.
    struct _call {
      uint64_t i;
    };

    struct _after_go {
      uint64_t i;
    };

    using _frame = std::variant<_call, _after_go>;
    list<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{i});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [i] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (i == 0) {
          _result = list<A>::nil();
        } else {
          uint64_t j = i - 1;
          _stack.emplace_back(_after_go{i});
          _stack.emplace_back(_call{j});
        }
      } else {
        auto [i] = std::move(std::get<_after_go>(_popped));
        _stack.pop_back();
        _result =
            list<A>::cons(f(std::sub_sat<uint64_t>(n, i)), std::move(_result));
      }
    }
    return _result;
  }

  /// `range start count` generates `start, start+1, ..., start+count-1`.
  static list<uint64_t> range(uint64_t start, uint64_t count0);

  /// `tails l` returns all suffixes.
  template <typename A> static list<list<A>> tails(const list<A> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<list<A>>> _root{};
    std::shared_ptr<list<list<A>>> *_write = nullptr;
    const list<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename list<A>::Nil>(cur_l->v())) {
        auto _value = list<list<A>>::cons(list<A>::nil(), list<list<A>>::nil());
        (_write ? *(*_write =
                        std::make_shared<list<list<A>>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[_, xs] = std::get<typename list<A>::Cons>(cur_l->v());
        auto _cell = typename list<list<A>>::Cons(*cur_l, nullptr);
        list<list<A>> &_node =
            _write ? *(*_write =
                           std::make_shared<list<list<A>>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename list<list<A>>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  /// `inits l` returns all prefixes (complex recursion pattern).
  template <typename A> static list<list<A>> inits(const list<A> &l) {
    // Explicit stack for the non-tail recursion of inits.
    struct _call {
      const list<A> *l;
    };

    struct _after_inits {
      A x;
    };

    using _frame = std::variant<_call, _after_inits>;
    list<list<A>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<A> &l = *l_ptr;
        if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
          _result = list<list<A>>::cons(list<A>::nil(), list<list<A>>::nil());
        } else {
          const auto &[x, xs] = std::get<typename list<A>::Cons>(l.v());
          _stack.emplace_back(_after_inits{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_inits>(_popped));
        _stack.pop_back();
        list<list<A>> _tmp2 = std::move(_result);
        _result = list<list<A>>::cons(list<A>::nil(), [&]() {
          auto map_cons = [&](const list<list<A>> &ys) -> list<list<A>> {
            // Explicit stack for the non-tail recursion of map_cons.
            struct _call {
              const list<list<A>> *ys;
            };

            struct _after_map_cons {
              list<A> z;
            };

            using _frame = std::variant<_call, _after_map_cons>;
            list<list<A>> _result{};
            crane::small_vector<_frame> _stack;
            _stack.emplace_back(_call{&ys});
            while (!_stack.empty()) {
              _frame &_popped = _stack.back();
              if (std::holds_alternative<_call>(_popped)) {
                auto [ys_ptr] = std::move(std::get<_call>(_popped));
                _stack.pop_back();
                const list<list<A>> &ys = *ys_ptr;
                if (std::holds_alternative<typename list<list<A>>::Nil>(ys.v())) {
                  _result = list<list<A>>::nil();
                } else {
                  const auto &[z, zs] =
                      std::get<typename list<list<A>>::Cons>(ys.v());
                  _stack.emplace_back(_after_map_cons{z});
                  _stack.emplace_back(_call{zs.get()});
                }
              } else {
                auto [z] = std::move(std::get<_after_map_cons>(_popped));
                _stack.pop_back();
                _result = list<list<A>>::cons(list<A>::cons(x, std::move(z)),
                                              std::move(_result));
              }
            }
            return _result;
          };
          return map_cons(_tmp2);
        }());
      }
    }
    return _result;
  }

  /// `scanl f acc l` returns intermediate fold results.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<B, F0 &, B &, const A &>
  static list<B> scanl(F0 &&f, const B &acc, const list<A> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<B>> _root{};
    std::shared_ptr<list<B>> *_write = nullptr;
    const list<A> *cur_l = &l;
    B cur_acc = acc;
    while (true) {
      if (std::holds_alternative<typename list<A>::Nil>(cur_l->v())) {
        auto _value = list<B>::cons(cur_acc, list<B>::nil());
        (_write ? *(*_write = std::make_shared<list<B>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename list<A>::Cons>(cur_l->v());
        B new_acc = f(cur_acc, x);
        auto _cell = typename list<B>::Cons(cur_acc, nullptr);
        list<B> &_node =
            _write ? *(*_write = std::make_shared<list<B>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename list<B>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        cur_acc = std::move(new_acc);
        continue;
      }
    }
    return std::move(*_root);
  }

  /// `group_by eq l` groups consecutive equal elements.
  template <typename A, typename F0>
  static list<list<A>> group_by_aux(F0 &&eq, const A &prev, const list<A> &acc,
                                    const list<A> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<list<A>>> _root{};
    std::shared_ptr<list<list<A>>> *_write = nullptr;
    const list<A> *cur_l = &l;
    list<A> cur_acc = acc;
    A cur_prev = prev;
    while (true) {
      if (std::holds_alternative<typename list<A>::Nil>(cur_l->v())) {
        auto _value = list<list<A>>::cons(cur_acc, list<list<A>>::nil());
        (_write ? *(*_write =
                        std::make_shared<list<list<A>>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<typename list<A>::Cons>(cur_l->v());
        if (eq(cur_prev, x)) {
          cur_l = xs.get();
          cur_acc = list<A>::cons(x, cur_acc);
          cur_prev = x;
          continue;
        }
        auto _cell = typename list<list<A>>::Cons(cur_acc, nullptr);
        list<list<A>> &_node =
            _write ? *(*_write =
                           std::make_shared<list<list<A>>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename list<list<A>>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        cur_acc = list<A>::cons(x, list<A>::nil());
        cur_prev = x;
        continue;
      }
    }
    return std::move(*_root);
  }

  template <typename A, typename F0>
  static list<list<A>> group_by(F0 &&eq, const list<A> &l) {
    if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
      return list<list<A>>::nil();
    } else {
      const auto &[x, xs] = std::get<typename list<A>::Cons>(l.v());
      return group_by_aux<A>(eq, x, list<A>::cons(x, list<A>::nil()), *xs);
    }
  }

  /// `chunks_of n l` splits into chunks of size n.
  template <typename A>
  static list<list<A>> chunks_of_aux(uint64_t n, const list<A> &l,
                                     uint64_t fuel) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<list<A>>> _root{};
    std::shared_ptr<list<list<A>>> *_write = nullptr;
    list<A> cur_l = l;
    while (true) {
      if (fuel == 0) {
        auto _value = list<list<A>>::nil();
        (_write ? *(*_write =
                        std::make_shared<list<list<A>>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      uint64_t f = fuel - 1;
      auto take = [&](uint64_t k, const list<A> &lst) -> list<A> {
        // Explicit stack for the non-tail recursion of take.
        struct _call {
          const list<A> *lst;
          uint64_t k;
        };

        struct _after_take {
          A x;
        };

        using _frame = std::variant<_call, _after_take>;
        list<A> _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{&lst, k});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            auto [lst_ptr, k] = std::move(std::get<_call>(_popped));
            _stack.pop_back();
            const list<A> &lst = *lst_ptr;
            if (k == 0) {
              _result = list<A>::nil();
            } else {
              uint64_t m = k - 1;
              if (std::holds_alternative<typename list<A>::Nil>(lst.v())) {
                _result = list<A>::nil();
              } else {
                const auto &[x, xs] = std::get<typename list<A>::Cons>(lst.v());
                _stack.emplace_back(_after_take{x});
                _stack.emplace_back(_call{xs.get(), m});
              }
            }
          } else {
            auto [x] = std::move(std::get<_after_take>(_popped));
            _stack.pop_back();
            _result = list<A>::cons(std::move(x), std::move(_result));
          }
        }
        return _result;
      };
      auto drop0 = [&](const list<A> &lst) -> list<A> {
        // Tail recursion as a loop.
        const list<A> *cur_lst = &lst;
        uint64_t cur_k = n;
        while (cur_k != 0) {
          uint64_t m = cur_k - 1;
          if (std::holds_alternative<typename list<A>::Nil>(cur_lst->v())) {
            return list<A>::nil();
          } else {
            const auto &[_, xs] =
                std::get<typename list<A>::Cons>(cur_lst->v());
            cur_lst = xs.get();
            cur_k = m;
          }
        }
        return *cur_lst;
      };
      if (std::holds_alternative<typename list<A>::Nil>(cur_l.v())) {
        auto _value = list<list<A>>::nil();
        (_write ? *(*_write =
                        std::make_shared<list<list<A>>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        list<A> chunk = take(n, cur_l);
        list<A> rest = drop0(cur_l);
        if (std::holds_alternative<typename list<A>::Nil>(chunk.v())) {
          auto _value = list<list<A>>::nil();
          (_write ? *(*_write =
                          std::make_shared<list<list<A>>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          auto _cell = typename list<list<A>>::Cons(chunk, nullptr);
          list<list<A>> &_node =
              _write ? *(*_write =
                             std::make_shared<list<list<A>>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<typename list<list<A>>::Cons>(_node.v_mut()).l;
          fuel = f;
          cur_l = std::move(rest);
          continue;
        }
      }
    }
    return std::move(*_root);
  }

  template <typename A>
  static list<list<A>> chunks_of(uint64_t n, const list<A> &l) {
    auto length = [&](const list<A> &l0) -> uint64_t {
      // Explicit stack for the non-tail recursion of length.
      struct _call {
        const list<A> *l0;
      };

      struct _after_length {};

      using _frame = std::variant<_call, _after_length>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{&l0});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [l0_ptr] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const list<A> &l0 = *l0_ptr;
          if (std::holds_alternative<typename list<A>::Nil>(l0.v())) {
            _result = 0;
          } else {
            const auto &[_, xs] = std::get<typename list<A>::Cons>(l0.v());
            _stack.emplace_back(_after_length{});
            _stack.emplace_back(_call{xs.get()});
          }
        } else {
          _stack.pop_back();
          ++_result;
        }
      }
      return _result;
    };
    return chunks_of_aux<A>(n, l, length(l) + 1);
  }

  /// `step_sum l` sums with conditional contributions: even values as-is, odd
  /// doubled.
  static uint64_t step_sum(const list<uint64_t> &l);
  /// `sum_abs l` sums absolute values (using monus for nat).
  static uint64_t sum_abs(const list<uint64_t> &l, uint64_t base);
  /// `four_elem l` multi-case pattern matching on list structure.
  static uint64_t four_elem(const list<uint64_t> &l);
  /// `between lo hi l` filters elements in range `lo, hi`.
  static list<uint64_t> between(uint64_t lo, uint64_t hi,
                                const list<uint64_t> &l);

  /// `count_matching p l` counts elements satisfying predicate.
  template <typename F0>
  static uint64_t count_matching(F0 &&p, const list<uint64_t> &l) {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const list<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<list<uint64_t>::Nil>(cur_l->v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[x, xs] = std::get<list<uint64_t>::Cons>(cur_l->v());
        if (p(x)) {
          ++_pending;
        }
        cur_l = xs.get();
      }
    }
  }

  /// `categorize k l` categorizes elements: 1 for \<k, 2 for =k, 3 for \>k.
  static uint64_t categorize(uint64_t k, const list<uint64_t> &l);
  /// `max_prefix_sum l` maximum prefix sum (Kadane-like).
  static uint64_t max_prefix_sum(const list<uint64_t> &l);
  /// `pairwise_sum l` sums consecutive pairs: `1,2,3,4` -\> `3,7`.
  static list<uint64_t> pairwise_sum(const list<uint64_t> &l);
  /// `weighted_sum i l` weighted sum with increasing weights.
  static uint64_t weighted_sum(uint64_t i, const list<uint64_t> &l);

  /// `zip_with f l1 l2` zips two lists with a function.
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

  /// `zip_longest l1 l2 def` zips with default for mismatched lengths.
  template <typename A>
  static list<std::pair<A, A>>
  zip_longest_aux(uint64_t fuel, const list<A> &l1, const list<A> &l2,
                  const A &default_) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<std::pair<A, A>>> _root{};
    std::shared_ptr<list<std::pair<A, A>>> *_write = nullptr;
    list<A> cur_l2 = l2;
    list<A> cur_l1 = l1;
    while (true) {
      if (fuel == 0) {
        auto _value = list<std::pair<A, A>>::nil();
        (_write ? *(*_write = std::make_shared<list<std::pair<A, A>>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      uint64_t f = fuel - 1;
      if (std::holds_alternative<typename list<A>::Nil>(cur_l1.v())) {
        if (std::holds_alternative<typename list<A>::Nil>(cur_l2.v())) {
          auto _value = list<std::pair<A, A>>::nil();
          (_write ? *(*_write = std::make_shared<list<std::pair<A, A>>>(
                          std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[y, ys] = std::get<typename list<A>::Cons>(cur_l2.v());
          auto _cell = typename list<std::pair<A, A>>::Cons(
              std::make_pair(default_, y), nullptr);
          list<std::pair<A, A>> &_node = _write
              ? *(*_write =
                      std::make_shared<list<std::pair<A, A>>>(std::move(_cell)))
              : _root.emplace(std::move(_cell));
          _write =
              &std::get<typename list<std::pair<A, A>>::Cons>(_node.v_mut()).l;
          cur_l2 = list<A>(*ys);
          cur_l1 = list<A>::nil();
          fuel = f;
          continue;
        }
      } else {
        const auto &[x, xs] = std::get<typename list<A>::Cons>(cur_l1.v());
        if (std::holds_alternative<typename list<A>::Nil>(cur_l2.v())) {
          auto _cell = typename list<std::pair<A, A>>::Cons(
              std::make_pair(x, default_), nullptr);
          list<std::pair<A, A>> &_node = _write
              ? *(*_write =
                      std::make_shared<list<std::pair<A, A>>>(std::move(_cell)))
              : _root.emplace(std::move(_cell));
          _write =
              &std::get<typename list<std::pair<A, A>>::Cons>(_node.v_mut()).l;
          cur_l2 = list<A>::nil();
          cur_l1 = list<A>(*xs);
          fuel = f;
          continue;
        } else {
          const auto &[y, ys] = std::get<typename list<A>::Cons>(cur_l2.v());
          auto _cell = typename list<std::pair<A, A>>::Cons(
              std::make_pair(x, y), nullptr);
          list<std::pair<A, A>> &_node = _write
              ? *(*_write =
                      std::make_shared<list<std::pair<A, A>>>(std::move(_cell)))
              : _root.emplace(std::move(_cell));
          _write =
              &std::get<typename list<std::pair<A, A>>::Cons>(_node.v_mut()).l;
          cur_l2 = list<A>(*ys);
          cur_l1 = list<A>(*xs);
          fuel = f;
          continue;
        }
      }
    }
    return std::move(*_root);
  }

  template <typename A>
  static list<std::pair<A, A>> zip_longest(const list<A> &l1, const list<A> &l2,
                                           const A &default_) {
    auto length = [&](const list<A> &l) -> uint64_t {
      // Explicit stack for the non-tail recursion of length.
      struct _call {
        const list<A> *l;
      };

      struct _after_length {};

      using _frame = std::variant<_call, _after_length>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{&l});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [l_ptr] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const list<A> &l = *l_ptr;
          if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
            _result = 0;
          } else {
            const auto &[_, xs] = std::get<typename list<A>::Cons>(l.v());
            _stack.emplace_back(_after_length{});
            _stack.emplace_back(_call{xs.get()});
          }
        } else {
          _stack.pop_back();
          ++_result;
        }
      }
      return _result;
    };
    uint64_t len = length(l1) + length(l2);
    return zip_longest_aux<A>(len + 1, l1, l2, default_);
  }

  /// `sliding_pairs l` returns consecutive pairs: `1,2,3` -\> `(1,2),(2,3)`.
  template <typename A>
  static list<std::pair<A, A>> sliding_pairs(const list<A> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<std::pair<A, A>>> _root{};
    std::shared_ptr<list<std::pair<A, A>>> *_write = nullptr;
    const list<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename list<A>::Nil>(cur_l->v())) {
        auto _value = list<std::pair<A, A>>::nil();
        (_write ? *(*_write = std::make_shared<list<std::pair<A, A>>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, xs] = std::get<typename list<A>::Cons>(cur_l->v());
        auto &&_sv0 = *xs;
        if (std::holds_alternative<typename list<A>::Nil>(_sv0.v())) {
          auto _value = list<std::pair<A, A>>::nil();
          (_write ? *(*_write = std::make_shared<list<std::pair<A, A>>>(
                          std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[b, _] = std::get<typename list<A>::Cons>(_sv0.v());
          auto _cell = typename list<std::pair<A, A>>::Cons(
              std::make_pair(a, b), nullptr);
          list<std::pair<A, A>> &_node = _write
              ? *(*_write =
                      std::make_shared<list<std::pair<A, A>>>(std::move(_cell)))
              : _root.emplace(std::move(_cell));
          _write =
              &std::get<typename list<std::pair<A, A>>::Cons>(_node.v_mut()).l;
          cur_l = xs.get();
          continue;
        }
      }
    }
    return std::move(*_root);
  }

  /// `partition3 p q l` partitions into 3 groups based on 2 predicates.
  template <typename F0, typename F1>
  static std::pair<std::pair<list<uint64_t>, list<uint64_t>>, list<uint64_t>>
  partition3(F0 &&p, F1 &&q, const list<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of partition3.
    struct _call {
      const list<uint64_t> *l;
    };

    struct _after_partition3 {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_partition3>;
    std::pair<std::pair<list<uint64_t>, list<uint64_t>>,
              list<uint64_t>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<list<uint64_t>::Nil>(l.v())) {
          _result = std::make_pair(
              std::make_pair(list<uint64_t>::nil(), list<uint64_t>::nil()),
              list<uint64_t>::nil());
        } else {
          const auto &[x, xs] = std::get<list<uint64_t>::Cons>(l.v());
          _stack.emplace_back(_after_partition3{x});
          _stack.emplace_back(_call{xs.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_partition3>(_popped));
        _stack.pop_back();
        auto [p0, cs] = std::move(_result);
        auto [as_, bs] = std::move(p0);
        if (p(x)) {
          _result = std::make_pair(
              std::make_pair(list<uint64_t>::cons(x, std::move(as_)),
                             std::move(bs)),
              std::move(cs));
        } else if (q(x)) {
          _result = std::make_pair(
              std::make_pair(std::move(as_),
                             list<uint64_t>::cons(x, std::move(bs))),
              std::move(cs));
        } else {
          _result =
              std::make_pair(std::make_pair(std::move(as_), std::move(bs)),
                             list<uint64_t>::cons(x, std::move(cs)));
        }
      }
    }
    return _result;
  }

  /// `transpose m` transposes a matrix (list of lists).
  template <typename A>
  static list<list<A>> transpose_fuel(uint64_t fuel, const list<list<A>> &m) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<list<A>>> _root{};
    std::shared_ptr<list<list<A>>> *_write = nullptr;
    list<list<A>> cur_m = m;
    while (true) {
      if (fuel == 0) {
        auto _value = list<list<A>>::nil();
        (_write ? *(*_write =
                        std::make_shared<list<list<A>>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      uint64_t f = fuel - 1;
      auto map_head = [&](const list<list<A>> &l) -> list<A> {
        // Explicit stack for the non-tail recursion of map_head.
        struct _call {
          const list<list<A>> *l;
        };

        struct _after_map_head {
          A h;
        };

        using _frame = std::variant<_call, _after_map_head>;
        list<A> _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{&l});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            auto [l_ptr] = std::move(std::get<_call>(_popped));
            _stack.pop_back();
            const list<list<A>> &l = *l_ptr;
            if (std::holds_alternative<typename list<list<A>>::Nil>(l.v())) {
              _result = list<A>::nil();
            } else {
              const auto &[y, rest] =
                  std::get<typename list<list<A>>::Cons>(l.v());
              if (std::holds_alternative<typename list<A>::Nil>(y.v())) {
                _result = list<A>::nil();
              } else {
                const auto &[h, _] = std::get<typename list<A>::Cons>(y.v());
                _stack.emplace_back(_after_map_head{h});
                _stack.emplace_back(_call{rest.get()});
              }
            }
          } else {
            auto [h] = std::move(std::get<_after_map_head>(_popped));
            _stack.pop_back();
            _result = list<A>::cons(std::move(h), std::move(_result));
          }
        }
        return _result;
      };
      auto map_tail = [&](const list<list<A>> &l) -> list<list<A>> {
        // Explicit stack for the non-tail recursion of map_tail.
        struct _call {
          const list<list<A>> *l;
        };

        struct _after_map_tail {
          std::shared_ptr<list<A>> t;
        };

        using _frame = std::variant<_call, _after_map_tail>;
        list<list<A>> _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{&l});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            auto [l_ptr] = std::move(std::get<_call>(_popped));
            _stack.pop_back();
            const list<list<A>> &l = *l_ptr;
            if (std::holds_alternative<typename list<list<A>>::Nil>(l.v())) {
              _result = list<list<A>>::nil();
            } else {
              const auto &[y, rest] =
                  std::get<typename list<list<A>>::Cons>(l.v());
              if (std::holds_alternative<typename list<A>::Nil>(y.v())) {
                _result = list<list<A>>::nil();
              } else {
                const auto &[_, t] = std::get<typename list<A>::Cons>(y.v());
                _stack.emplace_back(_after_map_tail{t});
                _stack.emplace_back(_call{rest.get()});
              }
            }
          } else {
            auto [t] = std::move(std::get<_after_map_tail>(_popped));
            _stack.pop_back();
            _result = list<list<A>>::cons(*t, std::move(_result));
          }
        }
        return _result;
      };
      if (std::holds_alternative<typename list<list<A>>::Nil>(cur_m.v())) {
        auto _value = list<list<A>>::nil();
        (_write ? *(*_write =
                        std::make_shared<list<list<A>>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[l, _] = std::get<typename list<list<A>>::Cons>(cur_m.v());
        if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
          auto _value = list<list<A>>::nil();
          (_write ? *(*_write =
                          std::make_shared<list<list<A>>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          list<A> heads = map_head(cur_m);
          list<list<A>> tails0 = map_tail(cur_m);
          if (std::holds_alternative<typename list<A>::Nil>(heads.v())) {
            auto _value = list<list<A>>::nil();
            (_write ? *(*_write =
                            std::make_shared<list<list<A>>>(std::move(_value)))
                    : _root.emplace(std::move(_value)));
            break;
          } else {
            auto _cell = typename list<list<A>>::Cons(heads, nullptr);
            list<list<A>> &_node =
                _write ? *(*_write = std::make_shared<list<list<A>>>(
                               std::move(_cell)))
                       : _root.emplace(std::move(_cell));
            _write = &std::get<typename list<list<A>>::Cons>(_node.v_mut()).l;
            cur_m = std::move(tails0);
            fuel = f;
            continue;
          }
        }
      }
    }
    return std::move(*_root);
  }

  template <typename A> static list<list<A>> transpose(const list<list<A>> &m) {
    return transpose_fuel<A>(100, m);
  }

  /// `map_accum_l f acc l` maps with accumulator from left.
  template <typename A, typename B, typename C, typename F0>
  static std::pair<C, list<B>> map_accum_l(F0 &&f, const C &acc,
                                           const list<A> &l) {
    // Explicit stack for the non-tail recursion of map_accum_l.
    struct _call {
      const list<A> *l;
      C acc;
    };

    struct _after_map_accum_l {
      B y;
    };

    using _frame = std::variant<_call, _after_map_accum_l>;
    std::pair<C, list<B>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l, acc});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr, acc] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<A> &l = *l_ptr;
        if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
          _result = std::make_pair(std::move(acc), list<B>::nil());
        } else {
          const auto &[x, xs] = std::get<typename list<A>::Cons>(l.v());
          auto [acc_, y] = f(std::move(acc), x);
          _stack.emplace_back(_after_map_accum_l{std::move(y)});
          _stack.emplace_back(_call{xs.get(), std::move(acc_)});
        }
      } else {
        auto [y] = std::move(std::get<_after_map_accum_l>(_popped));
        _stack.pop_back();
        auto [acc_p, ys] = std::move(_result);
        _result = std::make_pair(std::move(acc_p),
                                 list<B>::cons(std::move(y), std::move(ys)));
      }
    }
    return _result;
  }

  /// `prefix_sums acc l` returns all prefix sums: `1,2,3` -\> `0,1,3,6`.
  static list<uint64_t> prefix_sums(uint64_t acc, const list<uint64_t> &l);
  /// `uniq_sorted l` removes consecutive duplicates from sorted list.
  static list<uint64_t> uniq_sorted(const list<uint64_t> &l);
  /// Helper: take first n elements.
  static list<uint64_t> take_n(uint64_t n, const list<uint64_t> &l);
  /// Helper: list length.
  static uint64_t len_list(const list<uint64_t> &l);
  /// `windows n l` returns all sliding windows of size n.
  static list<list<uint64_t>> windows_aux(uint64_t fuel, uint64_t n,
                                          const list<uint64_t> &l);
  static list<list<uint64_t>> windows(uint64_t n, const list<uint64_t> &l);
  /// `is_prefix_of l1 l2` checks if l1 is a prefix of l2.
  static bool is_prefix_of(const list<uint64_t> &l1, const list<uint64_t> &l2);
  /// `lookup_all key l` finds all values for key in association list.
  static list<uint64_t>
  lookup_all(uint64_t key, const list<std::pair<uint64_t, uint64_t>> &l);

  /// `delete_by eq x l` deletes first element equal to x by custom equality.
  template <typename F0>
  static list<uint64_t> delete_by(F0 &&eq, uint64_t x,
                                  const list<uint64_t> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<uint64_t>> _root{};
    std::shared_ptr<list<uint64_t>> *_write = nullptr;
    const list<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<list<uint64_t>::Nil>(cur_l->v())) {
        auto _value = list<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<list<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, ys] = std::get<list<uint64_t>::Cons>(cur_l->v());
        if (eq(x, y)) {
          auto _value = *ys;
          (_write ? *(*_write =
                          std::make_shared<list<uint64_t>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        }
        auto _cell = list<uint64_t>::Cons(y, nullptr);
        list<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<list<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<list<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = ys.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  /// `find_indices p l` returns list of indices where predicate holds.
  template <typename F0>
  static list<uint64_t> find_indices_aux(F0 &&p, const list<uint64_t> &l,
                                         uint64_t i) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<list<uint64_t>> _root{};
    std::shared_ptr<list<uint64_t>> *_write = nullptr;
    const list<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<list<uint64_t>::Nil>(cur_l->v())) {
        auto _value = list<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<list<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<list<uint64_t>::Cons>(cur_l->v());
        if (p(x)) {
          auto _cell = list<uint64_t>::Cons(i, nullptr);
          list<uint64_t> &_node =
              _write ? *(*_write =
                             std::make_shared<list<uint64_t>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<list<uint64_t>::Cons>(_node.v_mut()).l;
          ++i;
          cur_l = xs.get();
          continue;
        }
        ++i;
        cur_l = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  template <typename F0>
  static list<uint64_t> find_indices(F0 &&p, const list<uint64_t> &l) {
    return find_indices_aux(p, l, 0);
  }

  /// `member x l` checks if x is in the list.
  static bool member(uint64_t x, const list<uint64_t> &l);
  /// `product l` multiplies all elements in the list.
  static uint64_t product(const list<uint64_t> &l);
  /// `sum_list l` sums all elements in the list.
  static uint64_t sum_list(const list<uint64_t> &l);

  /// `flatten l` flattens a list of lists.
  template <typename A> static list<A> flatten(const list<list<A>> &l) {
    // Explicit stack for the non-tail recursion of flatten.
    struct _call {
      const list<list<A>> *l;
    };

    struct _after_flatten {
      list<A> xs;
    };

    using _frame = std::variant<_call, _after_flatten>;
    list<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<list<A>> &l = *l_ptr;
        if (std::holds_alternative<typename list<list<A>>::Nil>(l.v())) {
          _result = list<A>::nil();
        } else {
          const auto &[xs, xss] = std::get<typename list<list<A>>::Cons>(l.v());
          _stack.emplace_back(_after_flatten{xs});
          _stack.emplace_back(_call{xss.get()});
        }
      } else {
        auto [xs] = std::move(std::get<_after_flatten>(_popped));
        _stack.pop_back();
        list<A> _tmp2 = std::move(_result);
        auto app = [&](const list<A> &l1, list<A> l2) -> list<A> {
          // Explicit stack for the non-tail recursion of app.
          struct _call {
            const list<A> *l1;
          };

          struct _after_app {
            A y;
          };

          using _frame = std::variant<_call, _after_app>;
          list<A> _result{};
          crane::small_vector<_frame> _stack;
          _stack.emplace_back(_call{&l1});
          while (!_stack.empty()) {
            _frame &_popped = _stack.back();
            if (std::holds_alternative<_call>(_popped)) {
              auto [l1_ptr] = std::move(std::get<_call>(_popped));
              _stack.pop_back();
              const list<A> &l1 = *l1_ptr;
              if (std::holds_alternative<typename list<A>::Nil>(l1.v())) {
                _result = l2;
              } else {
                const auto &[y, ys] = std::get<typename list<A>::Cons>(l1.v());
                _stack.emplace_back(_after_app{y});
                _stack.emplace_back(_call{ys.get()});
              }
            } else {
              auto [y] = std::move(std::get<_after_app>(_popped));
              _stack.pop_back();
              _result = list<A>::cons(std::move(y), std::move(_result));
            }
          }
          return _result;
        };
        _result = app(std::move(xs), std::move(_tmp2));
      }
    }
    return _result;
  }

  /// `flatten_nested l` alternative flatten with different pattern: flattens
  /// one level at a time. Pattern: [] :: rest -\> flatten rest, (x :: xs) ::
  /// rest -\> x :: flatten (xs :: rest).
  static list<uint64_t> flatten_nested_fuel(uint64_t fuel,
                                            const list<list<uint64_t>> &l);
  static uint64_t sum_list_lengths(const list<list<uint64_t>> &l);
  static list<uint64_t> flatten_nested(const list<list<uint64_t>> &l);
  /// `compress l` removes consecutive duplicates: `1,1,2,2,2,3` -\> `1,2,3`.
  static list<uint64_t> compress(const list<uint64_t> &l);
  /// `group_pairs l` groups consecutive elements into pairs: `1,2,3,4` -\>
  /// `(1,2),(3,4)`.
  static list<std::pair<uint64_t, uint64_t>>
  group_pairs(const list<uint64_t> &l);
  /// `swizzle l` separates elements by position: `1,2,3,4` -\> (`1,3`,`2,4`).
  static std::pair<list<uint64_t>, list<uint64_t>>
  swizzle(const list<uint64_t> &l);
  /// `index_of_aux x l i` finds first index of x in l starting from i.
  static uint64_t index_of_aux(uint64_t x, const list<uint64_t> &l, uint64_t i);
  static uint64_t index_of(uint64_t x, const list<uint64_t> &l);
  /// `interleave l1 l2` interleaves two lists: `1,2` `3,4` -\> `1,3,2,4`.
  static list<uint64_t> interleave(const list<uint64_t> &l1,
                                   const list<uint64_t> &l2);
  /// `lookup key l` finds value for key in association list.
  static uint64_t lookup(uint64_t key,
                         const list<std::pair<uint64_t, uint64_t>> &l);
  /// `group l` groups consecutive equal elements: `1,1,2,2,2,3` -\>
  /// `1,1],[2,2,2],[3`.
  static list<list<uint64_t>> group_fuel(uint64_t fuel,
                                         const list<uint64_t> &l);
  static list<list<uint64_t>> group(const list<uint64_t> &l);
  /// Internal helper: reverse a list.
  static list<uint64_t> rev_helper(list<uint64_t> acc, const list<uint64_t> &l);
  /// `reverse_insert x l` inserts x and reverses at each step.
  static list<uint64_t> reverse_insert(uint64_t x, const list<uint64_t> &l);
  /// Internal helper: append lists.
  static list<uint64_t> app_helper(const list<uint64_t> &l1, list<uint64_t> l2);
  /// `double_append l1 l2` appends with doubling: `1,2` `3` -\> `1,3,3,3,3`.
  static list<uint64_t> double_append(const list<uint64_t> &l1,
                                      list<uint64_t> l2);
  /// `remove_if_sum_even l` removes element if sum with next is even.
  static list<uint64_t> remove_if_sum_even(const list<uint64_t> &l);
  /// `split_at n l` splits list at index n into (prefix, suffix).
  static std::pair<list<uint64_t>, list<uint64_t>>
  split_at(uint64_t n, const list<uint64_t> &l);

  /// `span p l` splits list at first element not satisfying p.
  template <typename F0>
  static std::pair<list<uint64_t>, list<uint64_t>>
  span(F0 &&p, const list<uint64_t> &l) {
    // Explicit stack for the non-tail recursion of span.
    struct _call {
      const list<uint64_t> *l;
    };

    struct _after_span {
      uint64_t x;
    };

    using _frame = std::variant<_call, _after_span>;
    std::pair<list<uint64_t>, list<uint64_t>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<uint64_t> &l = *l_ptr;
        if (std::holds_alternative<list<uint64_t>::Nil>(l.v())) {
          _result =
              std::make_pair(list<uint64_t>::nil(), list<uint64_t>::nil());
        } else {
          const auto &[x, xs] = std::get<list<uint64_t>::Cons>(l.v());
          if (p(x)) {
            _stack.emplace_back(_after_span{x});
            _stack.emplace_back(_call{xs.get()});
          } else {
            _result = std::make_pair(list<uint64_t>::nil(), l);
          }
        }
      } else {
        auto [x] = std::move(std::get<_after_span>(_popped));
        _stack.pop_back();
        auto [a, b] = std::move(_result);
        _result =
            std::make_pair(list<uint64_t>::cons(x, std::move(a)), std::move(b));
      }
    }
    return _result;
  }

  /// `unzip l` splits list of pairs into two lists.
  static std::pair<list<uint64_t>, list<uint64_t>>
  unzip(const list<std::pair<uint64_t, uint64_t>> &l);
  /// `nth n l default` returns nth element or default if out of bounds.
  static uint64_t nth(uint64_t n, const list<uint64_t> &l, uint64_t default_);
  /// `last l default` returns last element or default if empty.
  static uint64_t last(const list<uint64_t> &l, uint64_t default_);
  /// `drop n l` drops first n elements.
  static list<uint64_t> drop(uint64_t n, const list<uint64_t> &l);
  /// `init l` returns all but last element.
  static list<uint64_t> init(const list<uint64_t> &l);
  /// `count x l` counts occurrences of x in l.
  static uint64_t count(uint64_t x, const list<uint64_t> &l);
  /// `maximum l` finds maximum element (returns 0 for empty list).
  static uint64_t maximum(const list<uint64_t> &l);
  /// `minmax l` finds both minimum and maximum in one pass.
  static std::pair<uint64_t, uint64_t> minmax(const list<uint64_t> &l);
  /// Helper for rotate_left.
  static list<uint64_t> rotate_left_fuel(uint64_t fuel, uint64_t n,
                                         const list<uint64_t> &l);
  /// `rotate_left n l` rotates list left by n positions: rotate 2 `1,2,3,4` -\>
  /// `3,4,1,2`.
  static list<uint64_t> rotate_left(uint64_t n, const list<uint64_t> &l);
  /// `intercalate sep lists` joins lists with separator: intercalate `0`
  /// `1,2],[3,4` -\> `1,2,0,3,4`.
  static list<uint64_t> intercalate(const list<uint64_t> &sep,
                                    const list<list<uint64_t>> &lists);
  /// `majority l` finds majority element using Boyer-Moore voting algorithm.
  /// Returns (candidate, count).
  static std::pair<uint64_t, uint64_t> majority(const list<uint64_t> &l);
  /// `zip3 l1 l2 l3` zips three lists into triples.
  static list<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>
  zip3(const list<uint64_t> &l1, const list<uint64_t> &l2,
       const list<uint64_t> &l3);
  /// `sum_and_count l` returns both sum and count in one pass.
  static std::pair<uint64_t, uint64_t> sum_and_count(const list<uint64_t> &l);
  /// `elem_at n l` returns element at index n (like nth but with different
  /// name).
  static std::optional<uint64_t> elem_at(uint64_t n, const list<uint64_t> &l);
};
