#pragma once
/// @file
/// Found by Ephyra (round 21, BDE flavour). `List.app` (`++`) under
/// `Mapping.BDE`, built as BDE tests are (`scripts/compile-bde.sh`).
///
/// Expected: compiles; `total = 6`.
///
/// Fixed: `app` is lowered modulo cons (TMC) and builds the result front to
/// back from a `bsl::optional<List<A>> _root`; the demand for `optional` was
/// raised, but a BDE header included only a fixed list of standard headers, so
/// `<bsl_optional.h>` was never included ("no template named 'optional' in
/// namespace 'bsl'"). A BDE header now includes every standard header demanded,
/// as `bsl_<h>.h` for what Crane writes in `bsl::`.

#include <atomic>
#include <bsl_concepts.h>
#include <bsl_functional.h>
#include <bsl_iostream.h>
#include <bsl_memory.h>
#include <bsl_optional.h>
#include <bsl_stdexcept.h>
#include <bsl_string.h>
#include <bsl_type_traits.h>
#include <bsl_variant.h>
#include <bsl_vector.h>
#include <utility>

using namespace BloombergLP;
template <class From, class To>
concept convertible_to = bsl::is_convertible<From, To>::value;

template <class T, class U>
concept same_as = bsl::is_same<T, U>::value && bsl::is_same<U, T>::value;

/// Polymorphic lists and some operations
template <typename t_A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    t_A d_a;
    bsl::shared_ptr<List<t_A>> d_l;
  };

  using variant_t = bsl::variant<Nil, Cons>;

private:
  // DATA
  variant_t d_v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : d_v_(_v) {}

  explicit List(Cons _v) : d_v_(bsl::move(_v)) {}

  static List<t_A> nil() { return List<t_A>(Nil{}); }

  static List<t_A> cons(t_A a, List<t_A> l) {
    return List<t_A>(
        Cons{bsl::move(a), bsl::make_shared<List<t_A>>(bsl::move(l))});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> bsl::shared_ptr<List<t_A>> {
      if (auto *_alt = bsl::get_if<Cons>(&_v)) {
        if (_alt->d_l && _alt->d_l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return bsl::move(_alt->d_l);
        }
      }
      return nullptr;
    };
    bsl::shared_ptr<List<t_A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return d_v_; }

  // ACCESSORS
  const variant_t &v() const { return d_v_; }

  template <typename A, typename F0>
    requires bsl::is_invocable_r_v<A, F0 &, A &&, const t_A &>
  A fold_left(F0 &&f, A a0) const {
    // Tail recursion as a loop.
    const List<t_A> *cur = this;
    A cur_a0 = bsl::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (bsl::holds_alternative<typename List<t_A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = bsl::get<typename List<t_A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(bsl::move(cur_a0), b);
      }
    }
  }

  /// Concatenation of two lists
  List<t_A> app(List<t_A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    bsl::optional<List<t_A>> _root{};
    bsl::shared_ptr<List<t_A>> *_write = nullptr;
    const List<t_A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (bsl::holds_alternative<typename List<t_A>::Nil>(_sv.v())) {
        auto _value = bsl::move(m);
        (_write ? *(*_write = bsl::make_shared<List<t_A>>(bsl::move(_value)))
                : _root.emplace(bsl::move(_value)));
        break;
      } else {
        const auto &[a, l1] = bsl::get<typename List<t_A>::Cons>(_sv.v());
        auto _cell = typename List<t_A>::Cons(a, nullptr);
        List<t_A> &_node =
            _write ? *(*_write = bsl::make_shared<List<t_A>>(bsl::move(_cell)))
                   : _root.emplace(bsl::move(_cell));
        _write = &bsl::get<typename List<t_A>::Cons>(_node.v_mut()).d_l;
        cur = l1.get();
        continue;
      }
    }
    return bsl::move(*_root);
  }
};

struct TmcOptionalBde {
  static inline const List<unsigned int> joined =
      List<unsigned int>::cons(
          1u, List<unsigned int>::cons(2u, List<unsigned int>::nil()))
          .app(List<unsigned int>::cons(3u, List<unsigned int>::nil()));
  static inline const unsigned int total =
      joined.template fold_left<unsigned int>(
          [](unsigned int _x0, unsigned int _x1) -> unsigned int {
            return _x0 + _x1;
          },
          0u);
};
