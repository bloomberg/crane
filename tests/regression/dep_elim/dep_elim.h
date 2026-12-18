#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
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

  template <typename U>
    requires crane_convertible<A, const U &>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
          }
        }()) {}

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
};

struct DepElim {
  struct fin {
    // TYPES
    struct FZ {
      uint64_t n;
    };

    struct FS {
      uint64_t n;
      std::shared_ptr<fin> a1;
    };

    using variant_t = std::variant<FZ, FS>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    fin() {}

    explicit fin(FZ _v) : v_(std::move(_v)) {}

    explicit fin(FS _v) : v_(std::move(_v)) {}

    static fin fz(uint64_t n) { return fin(FZ{n}); }

    static fin fs(uint64_t n, crane::shared_child_slot<fin> a1) {
      return fin(FS{n, a1.take()});
    }

    // MANIPULATORS
    ~fin() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<fin> {
        if (auto *_alt = std::get_if<FS>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<fin> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    fin(const fin &) = default;
    fin &operator=(const fin &) = default;
    fin(fin &&) = default;
    fin &operator=(fin &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t fin_to_nat(uint64_t) const {
      std::size_t _pending = 0;
      const fin *cur = this;
      while (const auto *f = std::get_if<FS>(&cur->v())) {
        const auto &[_, f_] = *f;
        ++_pending;
        cur = f_.get();
      }
      return _pending;
    }

    template <typename P, typename F, typename G>
    P fin_rec(F &&fZ, G &&fS, uint64_t _x) const {
      return this->template fin_rect<P>(fZ, fS, _x);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P fin_rect(F &&fZ, G &&fS, uint64_t _x) const {
      const fin *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const fin *_self;
        uint64_t _x;
      };

      struct _after_fin_rect {
        uint64_t n0;
        std::shared_ptr<fin> f0;
      };

      using _frame = std::variant<_call, _after_fin_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, _x});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, _x] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<FZ>(_self->v())) {
            const auto &[n0] = std::get<FZ>(_self->v());
            _result = fZ(n0);
          } else {
            const auto &[n0, f0] = std::get<FS>(_self->v());
            _stack.emplace_back(_after_fin_rect{n0, f0});
            _stack.emplace_back(_call{f0.get(), n0});
          }
        } else {
          auto [n0, f0] = std::move(std::get<_after_fin_rect>(_popped));
          _stack.pop_back();
          _result = fS(n0, *f0, std::move(_result));
        }
      }
      return _result;
    }
  };

  template <typename A> struct vec {
    // TYPES
    struct Vnil {};

    struct Vcons {
      uint64_t n;
      A a1;
      std::shared_ptr<vec<A>> a2;
    };

    using variant_t = std::variant<Vnil, Vcons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    vec() {}

    explicit vec(Vnil _v) : v_(_v) {}

    explicit vec(Vcons _v) : v_(std::move(_v)) {}

    template <typename U>
      requires crane_convertible<A, const U &>
    vec(const vec<U> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename vec<U>::Vnil>(_other.v())) {
              return Vnil{};
            } else {
              const auto &[n, a1, a2] =
                  std::get<typename vec<U>::Vcons>(_other.v());
              return Vcons{
                  n,
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const U &>) {
                      return crane_convert<A>(a1);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  a2 ? std::make_shared<vec<A>>(crane_convert<vec<A>>(*a2))
                     : nullptr};
            }
          }()) {}

    static vec<A> vnil() { return vec<A>(Vnil{}); }

    static vec<A> vcons(uint64_t n, A a1, crane::shared_child_slot<vec<A>> a2) {
      return vec<A>(Vcons{n, std::move(a1), a2.take()});
    }

    // MANIPULATORS
    ~vec() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<vec<A>> {
        if (auto *_alt = std::get_if<Vcons>(&_v)) {
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a2);
          }
        }
        return nullptr;
      };
      std::shared_ptr<vec<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    vec(const vec &) = default;
    vec &operator=(const vec &) = default;
    vec(vec &&) = default;
    vec &operator=(vec &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    vec<A> vec_tail(uint64_t) const {
      if (std::holds_alternative<Vnil>(this->v())) {
        return crane::any_cast<vec<crane::obj>>(
            ([]() -> crane::obj { throw std::logic_error("unreachable"); })());
      }
      const auto &[_, _, xs] = std::get<Vcons>(this->v());
      return *xs;
    }

    A vec_head(uint64_t) const {
      if (std::holds_alternative<Vnil>(this->v())) {
        return crane_any_cast<A>(
            ([]() -> crane::obj { throw std::logic_error("unreachable"); })());
      }
      const auto &[_, x, _] = std::get<Vcons>(this->v());
      return x;
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &>
    vec<T1> vec_map(uint64_t, F &&f) const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<vec<T1>> _root{};
      std::shared_ptr<vec<T1>> *_write = nullptr;
      const vec<A> *cur = this;
      while (const auto *v = std::get_if<Vcons>(&cur->v())) {
        const auto &[n0, x, xs] = *v;
        auto _cell = typename vec<T1>::Vcons(n0, f(x), nullptr);
        vec<T1> &_node =
            _write ? *(*_write = std::make_shared<vec<T1>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename vec<T1>::Vcons>(_node.v_mut()).a2;
        cur = xs.get();
      }
      auto _value = vec<T1>::vnil();
      (_write ? *(*_write = std::make_shared<vec<T1>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }

    List<A> vec_to_list(uint64_t) const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<List<A>> _root{};
      std::shared_ptr<List<A>> *_write = nullptr;
      const vec<A> *cur = this;
      while (const auto *v = std::get_if<Vcons>(&cur->v())) {
        const auto &[_, x, xs] = *v;
        auto _cell = typename List<A>::Cons(x, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur = xs.get();
      }
      auto _value = List<A>::nil();
      (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }

    template <typename T1, typename F>
    T1 vec_rec(T1 vnil0, F &&vcons0, uint64_t _x) const {
      return this->template vec_rect<T1>(std::move(vnil0), vcons0, _x);
    }

    template <typename T1, typename F>
    T1 vec_rect(T1 vnil0, F &&vcons0, uint64_t _x) const {
      const vec<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const vec<A> *_self;
        uint64_t _x;
      };

      struct _after_vec_rect {
        uint64_t n0;
        A a;
        std::shared_ptr<vec<A>> v0;
      };

      using _frame = std::variant<_call, _after_vec_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, _x});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, _x] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Vnil>(_self->v())) {
            _result = vnil0;
          } else {
            const auto &[n0, a, v0] = std::get<Vcons>(_self->v());
            _stack.emplace_back(_after_vec_rect{n0, a, v0});
            _stack.emplace_back(_call{v0.get(), n0});
          }
        } else {
          auto [n0, a, v0] = std::move(std::get<_after_vec_rect>(_popped));
          _stack.pop_back();
          _result = vcons0(n0, a, *v0, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct avail {
    // TYPES
    struct Present {
      uint64_t a0;
    };

    struct Absent {};

    using variant_t = std::variant<Present, Absent>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    avail() {}

    explicit avail(Present _v) : v_(std::move(_v)) {}

    explicit avail(Absent _v) : v_(_v) {}

    static avail present(uint64_t a0) { return avail(Present{a0}); }

    static avail absent() { return avail(Absent{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t get_present() const {
      if (std::holds_alternative<Absent>(this->v())) {
        return crane::any_cast<uint64_t>(
            ([]() -> crane::obj { throw std::logic_error("unreachable"); })());
      }
      const auto &[n] = std::get<Present>(this->v());
      return n;
    }

    template <typename P, typename F>
    P avail_rec(F &&present0, P absent0, bool _x) const {
      return this->template avail_rect<P>(present0, std::move(absent0), _x);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P avail_rect(F &&present0, P absent0, bool) const {
      if (std::holds_alternative<Absent>(this->v())) {
        return absent0;
      }
      const auto &[n] = std::get<Present>(this->v());
      return present0(n);
    }
  };

  static constexpr uint64_t test_fin0 = 0;
  static constexpr uint64_t test_fin2 = 2;
  static inline const vec<uint64_t> my_vec = vec<uint64_t>::vcons(
      2, 10, vec<uint64_t>::vcons(
                 1, 20, vec<uint64_t>::vcons(0, 30, vec<uint64_t>::vnil())));
  static inline const List<uint64_t> test_vec_list = my_vec.vec_to_list(3);
  static inline const uint64_t test_vec_head = my_vec.vec_head(2);
  static inline const List<uint64_t> test_vec_tail_list =
      my_vec.vec_tail(2).vec_to_list(2);
  static inline const List<uint64_t> test_vec_map =
      my_vec.template vec_map<uint64_t>(3,
                                        [](uint64_t n) {
                                          return n + 1;
                                        })
          .vec_to_list(3);
  static inline const uint64_t test_present = avail::present(42).get_present();
};
