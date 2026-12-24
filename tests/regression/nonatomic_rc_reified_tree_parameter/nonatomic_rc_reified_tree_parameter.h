#pragma once
/// @file
/// Reified trees under `Set Crane NonAtomicRc`. `crane_itree.h` builds, links
/// and returns trees as `std::shared_ptr<ITree<R>>`, so every tree type Crane
/// writes is that pointer too, never the unit's `crane::rc`: a tree taken as a
/// parameter, returned, stored in a constructor's field and captured by a
/// lambda. The driver checks the values the `Example`s below prove.

#define CRANE_NON_ATOMIC_RC 1
#include "rc.h"
#include "small_vector.h"
#include <crane_itree.h>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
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
    crane::rc<List<A>> l;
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

  static List<A> cons(A a, crane::child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> crane::rc<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    crane::rc<List<A>> _cur = _next(v_mut());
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &>
  List<T1> map(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    crane::rc<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      auto _cell = typename List<T1>::Cons(f(a), nullptr);
      List<T1> &_node =
          _write ? *(*_write = crane::make_rc<List<T1>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
      cur = l0.get();
    }
    auto _value = List<T1>::nil();
    (_write ? *(*_write = crane::make_rc<List<T1>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct NonatomicRcReifiedTreeParameter {
  struct voidE {
    voidE() = delete;
  };

  template <typename R>
  static std::optional<R> runv(uint64_t fuel,
                               const std::shared_ptr<ITree<R>> &t0) {
    if (fuel == 0) {
      return std::optional<R>();
    }
    uint64_t f = fuel - 1;
    itreeF_t<R> _cs = t0->observe();
    if (std::holds_alternative<typename ITree<R>::Ret>(_cs)) {
      R r = std::get_if<typename ITree<R>::Ret>(&_cs)->value;
      return std::make_optional<R>(std::move(r));
    } else if (std::holds_alternative<typename ITree<R>::Tau>(_cs)) {
      std::shared_ptr<ITree<R>> t_ =
          std::get_if<typename ITree<R>::Tau>(&_cs)->next;
      return runv<R>(f, t_);
    } else {
      auto _x = crane_event_as<crane::obj>(
          std::get_if<typename ITree<R>::Vis>(&_cs)->effect);
      auto _x0 = std::get_if<typename ITree<R>::Vis>(&_cs)->cont;
      throw std::logic_error("absurd case");
    }
  }

  static uint64_t obv(const std::shared_ptr<ITree<uint64_t>> &t0);
  /// A tree as a parameter and as the result.
  static std::shared_ptr<ITree<uint64_t>>
  idt(const std::shared_ptr<ITree<uint64_t>> &t0);
  static std::shared_ptr<ITree<uint64_t>>
  addt(uint64_t n, std::shared_ptr<ITree<uint64_t>> t0);
  static std::shared_ptr<ITree<uint64_t>>
  taus(uint64_t k, std::shared_ptr<ITree<uint64_t>> t0);

  /// A tree in a constructor's field.
  struct held {
    // TYPES
    struct Held0 {
      std::shared_ptr<ITree<uint64_t>> a0;
      uint64_t a1;
    };

    struct Pair {
      crane::rc<held> a0;
      crane::rc<held> a1;
    };

    using variant_t = std::variant<Held0, Pair>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    held() {}

    explicit held(Held0 _v) : v_(std::move(_v)) {}

    explicit held(Pair _v) : v_(std::move(_v)) {}

    static held held0(std::shared_ptr<ITree<uint64_t>> a0, uint64_t a1) {
      return held(Held0{std::move(a0), a1});
    }

    static held pair(crane::child_slot<held> a0, crane::child_slot<held> a1) {
      return held(Pair{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~held() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Held0>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Pair>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<crane::rc<held>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Pair>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
      };
      _drain(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (_cur.use_count() == 1) {
          _drain(_cur->v_mut());
        }
      }
    }

    held(const held &) = default;
    held &operator=(const held &) = default;
    held(held &&) = default;
    held &operator=(held &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<
      P, F &, const std::shared_ptr<ITree<uint64_t>> &, const uint64_t &>
  static P held_rect(F &&held0, G &&pair, const held &h) {
    if (std::holds_alternative<held::Held0>(h.v())) {
      const auto &[i, n] = std::get<held::Held0>(h.v());
      return held0(i, n);
    } else {
      const auto &[h0, h1] = std::get<held::Pair>(h.v());
      return pair(*h0, held_rect<P>(held0, pair, *h0), *h1,
                  held_rect<P>(held0, pair, *h1));
    }
  }

  template <typename P, typename F, typename G>
  static P held_rec(F &&held0, G &&pair, const held &h) {
    return held_rect<P>(held0, pair, h);
  }

  static std::shared_ptr<ITree<uint64_t>> run_held(const held &h);
  static held mk_held(const std::shared_ptr<ITree<uint64_t>> &t0);
  /// A tree captured by a lambda.
  static std::shared_ptr<ITree<uint64_t>>
  scale(std::shared_ptr<ITree<uint64_t>> t0, uint64_t k);
  static List<uint64_t>
  apply_all(const crane::fn<std::shared_ptr<ITree<uint64_t>>(uint64_t)> &f,
            const List<uint64_t> &ks);
  static inline const uint64_t t = obv(idt(itree_ret(UINT64_C(3))));
  static inline const uint64_t t_add =
      obv(addt(4, taus(3, itree_ret(UINT64_C(5)))));
  static inline const uint64_t t_held =
      obv(run_held(mk_held(itree_tau(itree_tau(itree_ret(UINT64_C(3)))))));
  static inline const List<uint64_t> t_scale = []() {
    return apply_all(
        []() {
          auto _pa0 = idt(itree_ret(UINT64_C(7)));
          return [=](uint64_t _x0) -> std::shared_ptr<ITree<uint64_t>> {
            return scale(_pa0, _x0);
          };
        }(),
        List<uint64_t>::of({0, 1, 2, 3}));
  }();
};
