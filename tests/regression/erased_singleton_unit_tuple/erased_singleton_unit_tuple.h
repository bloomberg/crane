#pragma once
/// @file

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename A> struct List;
enum class Sym;
/// Runtime bad_any_cast repro (now fixed). Mirrors Crane's codegen for
/// theories/Parser/Defs.v's `rev_tuple_cons_case`:
/// exact (concat_tuple (rev xs') `x` (f xs' vs) (v, tt)).
/// The singleton tuple `(v, tt) : symbols_semty [x]` -- where `symbols_semty
/// gamma := tuple (map symbol_semty gamma)` erases to std::any and `v` is
/// destructured from an erased tuple (so it is std::any) -- was emitted by
/// Crane
/// as
/// std::make_pair(v, std::monostate{})
/// i.e. a `std::pair<std::any, std::monostate>`: the `tt : unit` component was
/// left as a raw `std::monostate{}` instead of being erased to
/// `std::any(std::monostate{})`. So the value's dynamic type was
/// `pair<any, monostate>`. But every consumer of an erased `symbols_semty`
/// destructures with <tt>std::any_cast\<std::pair\<std::any,
/// std::any\>\>(\.\.\.)</tt>, which
/// requires the boxed type to be EXACTLY `pair<any,any>` -\> std::bad_any_cast
/// at
/// runtime.
///
/// Root cause: the producer-side "box each component when the pair flows into a
/// value-dependent erased slot" logic (`flows_into_erased_slot` in
/// gen_expr_custom_cons) keys on <tt>resolves_to_any_type
/// tctx\.current_cpp_return_type</tt>. head1's return type `syms_semty [A]` is
/// a
/// MULTI-LEVEL alias (`syms_semty -> tuple -> std::any`);
/// `resolves_to_any_type`
/// only followed one level (via `find_type_opt`, which has no entry for a
/// type-level Definition), so it returned false and the `unit` component was
/// left
/// unboxed.  Fix (translation.ml): `resolves_to_any_type` now also follows the
/// `using`-alias expansion recorded as a typedef
/// (<tt>Table\.lookup_typedef_unchecked</tt>)
/// for `ConstRef`s, so the `syms_semty -> tuple -> std::any` chain resolves and
/// both components get boxed to `pair<any,any>`.
///
/// Repro: cons_sem builds erased tuples correctly (generic over head symbol
/// and tail list -\> make_pair(any(v), rest), a proper pair\<any,any\>).
/// head1 mirrors rev_tuple_cons_case's `(v, tt)`: a singleton erased tuple
/// from an erased head.  firstOf is a generic consumer destructuring an erased
/// tuple as pair\<any,any\>.  check feeds head1's output into firstOf.
/// (cons_sem builds the input from a runtime `n` so we avoid an unrelated
/// concrete-literal-to-erased coercion artifact at static-init time.)
using tuple = crane::obj;
using sym_semty = crane::obj;
using syms_semty = tuple;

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

enum class Sym { A, B };
syms_semty cons_sem(Sym _x, const List<Sym> &_x0, sym_semty v, syms_semty rest);
syms_semty head1(const List<Sym> &_x, syms_semty vs);
uint64_t firstOf(const List<Sym> &_x, syms_semty t);
uint64_t check(uint64_t n);
