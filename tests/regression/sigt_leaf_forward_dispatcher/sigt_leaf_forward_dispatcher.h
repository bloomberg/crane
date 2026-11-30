#pragma once
/// @file

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <functional>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <variant>

template <typename A> struct List;
template <typename A, typename P> struct SigT;
using domty = crane::obj;
using pred_ty = crane::obj;
using act_ty = crane::obj;

struct Bool {
  static bool eqb(bool b1, bool b2);
};

struct Ascii0 {
  static bool eqb0(char a, char b);
};

struct String0 {
  static bool eqb1(const std::string &s1, const std::string &s2);
};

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
};

/// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
/// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
template <typename A, typename P> struct SigT {
  // DATA
  A x;
  P a1;

  // ACCESSORS
  SigT<A, P> clone() const { return {x, a1}; }

  template <typename CraneU0, typename CraneU1>
  operator SigT<CraneU0, CraneU1>() const {
    return {[&]() -> CraneU0 {
              if constexpr (crane_convertible<CraneU0, const A &>) {
                return crane_convert<CraneU0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> CraneU1 {
              if constexpr (crane_convertible<CraneU1, const P &>) {
                return crane_convert<CraneU1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }
};

/// Unlike `sigt_leaf_forward_topfn`, which writes the action closure directly
/// at the entry's definition site, this test routes the action through a
/// SINGLE shared dispatcher function (mk_action) with one `match` over the
/// production id -- the shape of the REAL grammar table (Parser.v/Defs.v),
/// which builds every production's predicate/action via
/// <tt>production_action (p : production) : predicate_semty p * action_semty p
/// := match p with \.\.\. end</tt> and only then stores `existT psem p
/// (production_action p)` per entry.
///
/// The consumer of the dispatched closure (run, via mk_action) is generic
/// over the runtime-varying index `n`, so it must read the closure's domain
/// (`domty n`, a value-dependent alias) through the fully-erased
/// representation `any_cast<pair<any,any>>`.  This forced two fixes: the
/// producer (garg) must DEEP-erase the pair components it returns into the
/// value-dependent `std::any` slot (so the stored value is `pair<any,any>`,
/// not `pair<string,unit>`), and the `pair_wrap`/`fst`/`snd` accessors must
/// not synthesize out-of-scope template parameters when casting an erased
/// field.  Both producer and consumer now agree on the deep-erased
/// representation.
bool wrap_string(const std::string &s);
using prod2 = std::pair<uint64_t, List<uint64_t>>;
using psem = std::pair<pred_ty, act_ty>;
using entry = SigT<prod2, psem>;
bool mk_action(uint64_t n, domty tup);
[[gnu::used]] inline const entry my_entry = SigT<prod2, psem>::existt(
    std::make_pair(UINT64_C(0), List<uint64_t>::nil()),
    std::make_pair(
        crane::obj(crane_erase_fn(
            [](domty _x0) -> bool { return mk_action(UINT64_C(0), _x0); })),
        crane::obj(crane_erase_fn(
            [](domty _x0) -> bool { return mk_action(UINT64_C(0), _x0); }))));
domty garg(uint64_t n);
bool run(const SigT<std::pair<uint64_t, List<uint64_t>>,
                    std::pair<crane::obj, crane::obj>> &e);
bool check();
