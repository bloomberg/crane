#pragma once
/// @file
/// Found by Ephyra round 31. `Datatypes.id` is declared at `crane::obj` (its
/// type is the alias `ID`), so `id f x` at a function `f` applies the box to
/// `x` through the erased convention and gets a box back. Two defects followed.
/// The call recovered that box at the type its position expects, and then again
/// as the declaration's own boxed result, an `any_cast` of a value that was no
/// longer a box: `bad_any_cast` at run time. And a match on `id f x` opened no
/// box at all: `_sv.v()` on a `crane::obj` ("no member named 'v'", also seen as
/// a Crane Bake failure), nor did a match through a mapping's case template
/// (`std::pair`): `bad_any_cast` on the boxed `pair<obj, obj>`, nor did a
/// record projection: `.px` on a `crane::obj`. A conditional standing for the
/// record was recovered at the type the enclosing body returns, `nat`, rather
/// than at the record's (under `CRANE_CHECK_IR`, "destination, unbox"). Passed
/// on to a function value -- `hd_or d l x`, `cf x` for a local `cf` -- the box
/// stayed shut ("no matching function for call").
///
/// Fixed: a call applying more arguments than its declaration takes does not
/// hand back the declaration's box (`Erasure.glob_declared_cod_erases`), and a
/// scrutinee lowering typed a box is opened at the matched type
/// (`Match_types.recover_erased_scrutinee`, `Match.gen_custom_cpp_case`,
/// `Match.inspected_record`), and an argument lowering typed a box is opened at
/// the parameter's type (`Application`).

#include "crane_fn.h"
#include "lazy.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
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

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }
};

struct Datatypes {
  template <typename A> static A id(A x);
};

struct IdFnResultUnboxed {
  struct pt {
    uint64_t px;
    bool py;
  };

  struct stream {
    // TYPES
    template <typename CraneS0 = stream> struct SCons_ {
      uint64_t a0;
      CraneS0 a1;
    };

    using SCons = SCons_<>;
    using variant_t = std::variant<SCons>;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    stream() {}

    explicit stream(SCons _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit stream(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static stream scons(uint64_t a0, stream a1) {
      return stream(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<0>, a0, std::move(a1)));
    }

    explicit stream(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

    template <typename F> static stream lazy_(F &&thunk) {
      return stream(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  static stream sconst(uint64_t n);
  static inline const List<uint64_t> as_value =
      Datatypes::id<crane::fn<List<uint64_t>(uint64_t)>>([](uint64_t) {
        return List<uint64_t>::cons(UINT64_C(1), List<uint64_t>::nil());
      })(UINT64_C(0));
  static uint64_t len(const List<uint64_t> &x);
  static inline const uint64_t as_argument =
      len(Datatypes::id<crane::fn<List<uint64_t>(uint64_t)>>([](uint64_t) {
        return List<uint64_t>::cons(
            UINT64_C(1),
            List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil()));
      })(UINT64_C(0)));
  static inline const uint64_t as_receiver =
      Datatypes::id<crane::fn<List<uint64_t>(uint64_t)>>([](uint64_t) {
        return List<uint64_t>::cons(
            UINT64_C(3),
            List<uint64_t>::cons(
                UINT64_C(4),
                List<uint64_t>::cons(UINT64_C(5), List<uint64_t>::nil())));
      })(UINT64_C(0)).length();
  static inline const uint64_t as_number =
      Datatypes::id<crane::fn<uint64_t(uint64_t)>>(
          [](uint64_t x) { return x + 1; })(UINT64_C(4));
  static List<uint64_t> dup(uint64_t n);
  static inline const uint64_t dup_len = dup(3).length();
  static inline const uint64_t matched_nil = []() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto id_1 =
        crane::immortal(Datatypes::id<crane::fn<List<uint64_t>(uint64_t)>>(
            [](uint64_t) { return List<uint64_t>::nil(); }));
    auto &&_sv = id_1(UINT64_C(0));
    if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
      return UINT64_C(7);
    } else {
      return UINT64_C(1);
    }
  }();
  static uint64_t head_or_7(uint64_t n);
  static inline const uint64_t matched_head = head_or_7(5);
  static inline const uint64_t stream_head = []() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto id_1 = crane::immortal(
        Datatypes::id<crane::fn<stream(bool)>>([](bool) { return sconst(9); }));
    auto &&_sv = id_1(true);
    const auto &[h, _] = std::get<stream::SCons>(_sv.v());
    return h;
  }();
  static inline const uint64_t pair_sum = []() -> uint64_t {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto id_1 = crane::immortal(
        Datatypes::id<crane::fn<std::pair<uint64_t, uint64_t>(uint64_t)>>(
            [](uint64_t k) { return std::make_pair(k, UINT64_C(2)); }));
    auto [a, b] = id_1(UINT64_C(5));
    return a + b;
  }();
  static inline const uint64_t pair_list_sum = []() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto id_1 = crane::immortal(
        Datatypes::id<crane::fn<List<std::pair<uint64_t, uint64_t>>(uint64_t)>>(
            [](uint64_t k) {
              return List<std::pair<uint64_t, uint64_t>>::cons(
                  std::make_pair(k, UINT64_C(3)),
                  List<std::pair<uint64_t, uint64_t>>::nil());
            }));
    auto &&_sv = id_1(UINT64_C(5));
    if (std::holds_alternative<List<std::pair<uint64_t, uint64_t>>::Nil>(
            _sv.v())) {
      return UINT64_C(0);
    } else {
      const auto &[p, _] =
          std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_sv.v());
      const auto &[a, b] = p;
      return a + b;
    }
  }();

  template <typename A> static A pick(bool b, A x, A y) {
    if (b) {
      return x;
    }
    return y;
  }

  static inline const uint64_t record_of_if = []() -> pt {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto id_1 = crane::immortal(
        Datatypes::id<crane::fn<pt(pt)>>([](pt y) { return y; }));
    if (pick<bool>(true, true, true)) {
      return id_1(pt{UINT64_C(3), true});
    } else {
      return pt{UINT64_C(0), true};
    }
  }().px;

  template <typename A> static A hd_or(A d, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return d;
    } else {
      const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
      return x;
    }
  }

  static inline const uint64_t excess_argument =
      hd_or<crane::fn<uint64_t(uint64_t)>>(
          [](uint64_t k) { return k + 7; },
          List<crane::fn<uint64_t(uint64_t)>>::nil())(
          Datatypes::id<crane::fn<uint64_t(uint64_t)>>(
              [](uint64_t k) { return k * 2; })(UINT64_C(5)));
  static inline const uint64_t local_callee_argument = []() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto id_1 =
        crane::immortal(Datatypes::id<crane::fn<uint64_t(uint64_t)>>(
            [](uint64_t l) { return l * 2; }));
    crane::fn<uint64_t(uint64_t)> cf = [](uint64_t k) { return k + 1; };
    return cf(UINT64_C(0)) + cf(id_1(UINT64_C(4)));
  }();
  static inline const uint64_t record_field =
      Datatypes::id<crane::fn<pt(uint64_t)>>(
          [](uint64_t k) { return pt{k, true}; })(UINT64_C(6)).px;
};

template <typename A> A Datatypes::id(A x) { return x; }
