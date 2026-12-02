#pragma once
/// @file
/// Found by Ephyra (round 21, BDE flavour). A coinductive stream under
/// `Mapping.BDE`, compiled the way BDE tests are (`scripts/compile-bde.sh`,
/// `-std=c++20`).
///
/// Expected: compiles; `total = 3 + 4 + 5 + 6 = 18`.
///
/// Fixed: two compile errors, both reached by any coinductive type:
/// - `theories/cpp/lazy.h` includes `word.h`, which read an aggregate's fields
/// with a structured binding pack (<tt>auto \&[\.\.\. fs] = x;</tt>), a C++26
/// feature. The runtime now reads an aggregate's fields through `aggregate.h`,
/// which binds them as a pack under C++26 and counts and binds them by name
/// under C++20 (`word.h`, `shared_variant.h`, `shared_block.h` and
/// `crane_bake.h` use it).
/// - the generated `lazy_` factory forwarded its thunk with
/// `bsl::forward<F>(thunk)`, which BDE does not declare; both flavours now
/// write `std::forward`.

#include "lazy.h"
#include <atomic>
#include <bsl_concepts.h>
#include <bsl_functional.h>
#include <bsl_iostream.h>
#include <bsl_memory.h>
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
};

struct CoinductiveBde {
  struct stream {
    // TYPES
    template <typename CraneS0 = stream> struct SCons_ {
      unsigned int d_a0;
      CraneS0 d_a1;
    };

    using SCons = SCons_<>;
    using variant_t = bsl::variant<SCons>;

  private:
    // DATA
    crane::lazy<variant_t> d_lazyV_;

  public:
    // CREATORS
    stream() {}

    explicit stream(SCons _v)
        : d_lazyV_(crane::lazy<variant_t>(variant_t(bsl::move(_v)))) {}

    explicit stream(crane::fn<variant_t()> _thunk)
        : d_lazyV_(crane::lazy<variant_t>(bsl::move(_thunk))) {}

    static stream scons(unsigned int a0, stream a1) {
      return stream(crane::lazy<variant_t>(
          bsl::in_place, bsl::in_place_index<0>, a0, bsl::move(a1)));
    }

    explicit stream(crane::lazy<variant_t> _cell) : d_lazyV_(bsl::move(_cell)) {
    }

    template <typename F> static stream lazy_(F &&thunk) {
      return stream(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return d_lazyV_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return d_lazyV_; }
  };

  static stream from(unsigned int n);
  static List<unsigned int> take(unsigned int k, const stream &s);
  static inline const unsigned int total =
      take(4u, from(3u)).template fold_left<unsigned int>(
          [](unsigned int _x0, unsigned int _x1) -> unsigned int {
            return _x0 + _x1;
          },
          0u);
};
