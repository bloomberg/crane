#pragma once
/// @file
/// A rank-3 parameter, `k : (forall X, list X -> list X) -> nat`, given a
/// function that applies its argument partially (`map (h (list nat))`), passed
/// a polymorphic constant `@nt4` and one declared at an alias. The box `k` is
/// applied to is opened into a generic lambda that `map`'s
/// `std::is_invocable_r_v` constraint asks about. With its return type deduced,
/// the satisfaction check instantiates its body, and clang (Apple 21 and
/// Homebrew 22.1.3) then emits the vtable of
/// `__shared_ptr_emplace<List<crane::obj>>` without its virtual members: the
/// program did not link. Valid C++; reduced:
/// {`template <class T> struct Box { virtual void f() {} }; template <class U> void g(U) { new Box<U>(); } template <class F> requires requires(F f) { f(0); } void map(F f) { f(0); } int main() { auto h = [](auto a) -> int { g(a); return 0; }; map([=](auto x) { return h(x); }); // undefined Box<int>::f() }`}
/// Writing `-> int` on the outer lambda links. Crane now states the generic
/// lambda's return type, the quantifier body's result. Found by Ephyra round 32
/// (FZ_RANK2).

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }

  List<A> tl() const {
    if (std::holds_alternative<typename List<A>::Nil>(this->v())) {
      return List<A>::nil();
    } else {
      const auto &[_, l_] = std::get<typename List<A>::Cons>(this->v());
      return *l_;
    }
  }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const A &>
  List<T1> map(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<T1>::nil();
        (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l0] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<T1>::Cons(f(a), nullptr);
        List<T1> &_node =
            _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
        cur = l0.get();
        continue;
      }
    }
    return std::move(*_root);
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

struct Rank3BoxLinkVtable {
  template <typename F, typename G> using ntr = crane::fn<G(F)>;

  template <typename A>
  static uint64_t ob_list(std::type_identity_t<crane::fn<uint64_t(A)>> f,
                          const List<A> &l) {
    return l.template fold_left<uint64_t>(
        [=, f = std::move(f)](uint64_t a, const A &x) {
          return a * 3 + f(x) + 1;
        },
        UINT64_C(1));
  }

  template <typename X> static List<X> nt4(List<X> a) { return a.app(a); }

  template <typename X> static List<X> nt5(const List<X> &l) { return l.tl(); }

  template <typename F0> static uint64_t use(F0 &&h) {
    return ob_list<List<List<uint64_t>>>(
        [](List<List<uint64_t>> _x0) -> uint64_t {
          return ob_list<List<uint64_t>>(
              [](const List<uint64_t> &l) {
                return l.template fold_left<uint64_t>(
                    [](uint64_t _x0, uint64_t _x1) -> uint64_t {
                      return _x0 + _x1;
                    },
                    UINT64_C(0));
              },
              _x0);
        },
        List<List<List<uint64_t>>>::cons(
            List<List<uint64_t>>::cons(
                List<uint64_t>::cons(
                    UINT64_C(8),
                    List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())),
                List<List<uint64_t>>::nil()),
            List<List<List<uint64_t>>>::cons(List<List<uint64_t>>::nil(),
                                             List<List<List<uint64_t>>>::nil()))
            .template map<List<List<uint64_t>>>(h)) +
           ob_list<uint64_t>(
               [](uint64_t n) { return n; },
               h(List<uint64_t>::cons(
                   UINT64_C(1),
                   List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil()))));
  }

  template <typename F0> static uint64_t rank3(F0 &&k) {
    return k([](const auto &a0) -> List<crane::obj> {
      return nt4<crane::obj>(crane_convert<List<crane::obj>>(a0));
    }) *
           7 +
           k([](const auto &a0) -> List<crane::obj> {
             return nt5<crane::obj>(crane_convert<List<crane::obj>>(a0));
           });
  }

  static inline const uint64_t t_1 = []() {
    return rank3([](const auto &h) {
      return use([=]<typename X>(const List<X> &x) -> List<X> {
        return crane_convert<List<X>>(h(x));
      });
    });
  }();
};
