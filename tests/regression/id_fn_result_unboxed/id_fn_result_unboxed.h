#pragma once
/// @file
/// Found by Ephyra round 31. <tt>Datatypes\.id</tt> is declared at `crane::obj`
/// (its type is the alias `ID`), so `id f x` at a function `f` applies the
/// box to `x` through the erased convention and gets a box back.  Two
/// defects followed.  The call recovered that box at the type its position
/// expects, and then again as the declaration's own boxed result, an
/// `any_cast` of a value that was no longer a box: `bad_any_cast` at run
/// time.  And a match on `id f x` opened no box at all: <tt>_sv\.v()</tt> on a
/// `crane::obj` ("no member named 'v'", also seen as a Crane Bake failure),
/// nor did a match through a mapping's case template (`std::pair`):
/// `bad_any_cast` on the boxed `pair<obj, obj>`, nor did a record
/// projection: <tt>\.px</tt> on a `crane::obj`.  A conditional standing for the
/// record was recovered at the type the enclosing body returns, `nat`,
/// rather than at the record's (under `CRANE_CHECK_IR`, "destination,
/// unbox").  Passed on to a function value -- `hd_or d l x`, `cf x` for a
/// local `cf` -- the box stayed shut ("no matching function for call").
///
/// Fixed: a call applying more arguments than its declaration takes does not
/// hand back the declaration's box
/// (<tt>Erasure\.glob_declared_cod_erases</tt>), and
/// a scrutinee lowering typed a box is opened at the matched type
/// (<tt>Match_types\.recover_erased_scrutinee</tt>,
/// <tt>Match\.gen_custom_cpp_case</tt>,
/// <tt>Match\.inspected_record</tt>), and an argument lowering typed a box is
/// opened at the parameter's type (`Application`).

#include "crane_fn.h"
#include "fn.h"
#include "lazy.h"
#include "obj.h"
#include "shared_block.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename A> struct List;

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
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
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

  uint64_t length() const {
    const List<A> *_self = this;

    // Explicit stack replaces the non-tail recursion of length: _call frames
    // are pending calls, _after frames resume a caller.
    struct _call {
      const List<A> *_self;
    };

    struct _after_length_in_Cons {};

    using _frame = std::variant<_call, _after_length_in_Cons>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<A> *_self = _f._self;
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = 0;
        } else {
          const auto &[_, a1] = std::get<typename List<A>::Cons>(_sv.v());
          _stack.emplace_back(_after_length_in_Cons{});
          _stack.emplace_back(_call{crane_raw(a1)});
        }
      } else {
        auto _f = std::move(std::get<_after_length_in_Cons>(_popped));
        _stack.pop_back();
        _result = (_result + 1);
      }
    }
    return _result;
  }
};

struct Datatypes {
  template <typename T1> static T1 id(T1 x);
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
      Datatypes::template id<crane::fn<List<uint64_t>(uint64_t)>>([](uint64_t) {
        return List<uint64_t>::cons(UINT64_C(1), List<uint64_t>::nil());
      })(UINT64_C(0));
  static uint64_t len(const List<uint64_t> &x0_);
  static inline const uint64_t as_argument = len(
      Datatypes::template id<crane::fn<List<uint64_t>(uint64_t)>>([](uint64_t) {
        return List<uint64_t>::cons(
            UINT64_C(1),
            List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil()));
      })(UINT64_C(0)));
  static inline const uint64_t as_receiver =
      Datatypes::template id<crane::fn<List<uint64_t>(uint64_t)>>([](uint64_t) {
        return List<uint64_t>::cons(
            UINT64_C(3),
            List<uint64_t>::cons(
                UINT64_C(4),
                List<uint64_t>::cons(UINT64_C(5), List<uint64_t>::nil())));
      })(UINT64_C(0)).length();
  static inline const uint64_t as_number =
      Datatypes::template id<crane::fn<uint64_t(uint64_t)>>(
          [](uint64_t x) { return x + 1; })(UINT64_C(4));
  static List<uint64_t> dup(uint64_t n);
  static inline const uint64_t dup_len = dup(UINT64_C(3)).length();
  static inline const uint64_t matched_nil = []() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto id_1 = crane::immortal(
        Datatypes::template id<crane::fn<List<uint64_t>(uint64_t)>>(
            [](uint64_t) { return List<uint64_t>::nil(); }));
    auto &&_sv = id_1(UINT64_C(0));
    if (std::holds_alternative<typename List<uint64_t>::Nil>(_sv.v())) {
      return UINT64_C(7);
    } else {
      return UINT64_C(1);
    }
  }();
  static uint64_t head_or_7(uint64_t n);
  static inline const uint64_t matched_head = head_or_7(UINT64_C(5));
  static inline const uint64_t stream_head = []() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto id_1 =
        crane::immortal(Datatypes::template id<crane::fn<stream(bool)>>(
            [](bool) { return sconst(UINT64_C(9)); }));
    auto &&_sv = id_1(true);
    const auto &[a0, _] = std::get<typename stream::SCons>(_sv.v());
    return a0;
  }();
  static inline const uint64_t pair_sum = []() -> uint64_t {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto id_1 = crane::immortal(Datatypes::template id<
        crane::fn<std::pair<uint64_t, uint64_t>(uint64_t)>>(
        [](uint64_t k) { return std::make_pair(k, UINT64_C(2)); }));
    auto [a, b] = id_1(UINT64_C(5));
    return a + b;
  }();
  static inline const uint64_t pair_list_sum = []() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto id_1 =
        crane::immortal(Datatypes::template id<
            crane::fn<List<std::pair<uint64_t, uint64_t>>(uint64_t)>>(
            [](uint64_t k) {
              return List<std::pair<uint64_t, uint64_t>>::cons(
                  std::make_pair(k, UINT64_C(3)),
                  List<std::pair<uint64_t, uint64_t>>::nil());
            }));
    auto &&_sv = id_1(UINT64_C(5));
    if (std::holds_alternative<
            typename List<std::pair<uint64_t, uint64_t>>::Nil>(_sv.v())) {
      return UINT64_C(0);
    } else {
      const auto &[a0, _] =
          std::get<typename List<std::pair<uint64_t, uint64_t>>::Cons>(_sv.v());
      const auto &[a, b] = a0;
      return a + b;
    }
  }();

  template <typename T1> static T1 pick(bool b, T1 x, T1 y) {
    if (b) {
      return x;
    }
    return y;
  }

  static inline const uint64_t record_of_if = []() -> pt {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto id_1 = crane::immortal(
        Datatypes::template id<crane::fn<pt(pt)>>([](pt y) { return y; }));
    if (pick<bool>(true, true, true)) {
      return id_1(pt{UINT64_C(3), true});
    } else {
      return pt{UINT64_C(0), true};
    }
  }().px;

  template <typename T1> static T1 hd_or(T1 d, const List<T1> &l) {
    if (std::holds_alternative<typename List<T1>::Nil>(l.v())) {
      return d;
    } else {
      const auto &[a0, _] = std::get<typename List<T1>::Cons>(l.v());
      return a0;
    }
  }

  static inline const uint64_t excess_argument =
      hd_or<crane::fn<uint64_t(uint64_t)>>(
          [](uint64_t k) { return k + 7; },
          List<crane::fn<uint64_t(uint64_t)>>::nil())(
          Datatypes::template id<crane::fn<uint64_t(uint64_t)>>(
              [](uint64_t k) { return k * 2; })(UINT64_C(5)));
  static inline const uint64_t local_callee_argument = []() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto id_1 =
        crane::immortal(Datatypes::template id<crane::fn<uint64_t(uint64_t)>>(
            [](uint64_t l) { return l * 2; }));
    crane::fn<uint64_t(uint64_t)> cf = [](uint64_t k) { return k + 1; };
    return cf(UINT64_C(0)) + cf(id_1(UINT64_C(4)));
  }();
  static inline const uint64_t record_field =
      Datatypes::template id<crane::fn<pt(uint64_t)>>(
          [](uint64_t k) { return pt{k, true}; })(UINT64_C(6)).px;
};

template <typename T1> T1 Datatypes::id(T1 x) { return x; }
