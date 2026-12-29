// Copyright 2025 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// crane::fn<R(A...)> -- a closure as a shared, immutable value.
//
// A Rocq function value is immutable, and copying one should copy a pointer,
// as it does in OCaml.  [std::function] owns its callable instead: a copy
// clones the closure and, recursively, every closure it captured, which made
// continuation-heavy code (an interaction tree's [bind]) spend most of its
// time allocating.  An [fn] is one pointer to a heap block holding a count, an
// entry point and the callable; a copy bumps the count and nothing is ever
// cloned.
//
// Sharing is sound only because the callable cannot change: the block stores
// it [const] and [operator()] is [const], so a closure body that moves out of
// its own captures -- which would leave the next call, from any copy, reading
// a moved-from value -- does not compile.  Only a callable that can be called
// through a [const] reference converts to an [fn].
//
// The block is a [shared_block], counted under the policy shared_block.h
// describes.
//
// Compile every translation unit with CRANE_FN_STATS to count blocks made,
// copies shared, calls and frees; the totals are written to stderr at exit.
#pragma once
#include <cstddef>
#include <functional>
#include <new>
#include <tuple>
#include <type_traits>
#include <utility>
#include <variant>
#include "pool.h"
#include "shared_block.h"
#ifdef CRANE_FN_STATS
#include <cstdio>
#endif

namespace crane {

#ifdef CRANE_FN_STATS
struct fn_stats_t {
  unsigned long long made = 0;   // blocks allocated
  unsigned long long closed = 0; // made from a callable holding nothing: no block
  unsigned long long shared = 0; // copies that bumped a count
  unsigned long long calls = 0;
  unsigned long long freed = 0;
  ~fn_stats_t() {
    std::fprintf(stderr, "crane::fn: made=%llu closed=%llu shared=%llu calls=%llu freed=%llu\n",
                 made, closed, shared, calls, freed);
  }
};
inline fn_stats_t &fn_stats() noexcept {
  static fn_stats_t s;
  return s;
}
#define CRANE_FN_STAT(field) (++::crane::fn_stats().field)
#else
#define CRANE_FN_STAT(field) ((void)0)
#endif

CRANE_RC_POLICY_BEGIN

template <class Sig> class fn;

namespace fn_detail {

// The entry for a saturated application of a curried function, [f(a)(b)]
// for an [f] whose result is itself an [fn]: a callable written as one
// lambda returning another -- a state monad's continuation -- runs the inner
// one where it is made, never boxing it into the [fn] the one-argument entry
// must return.  OCaml compiles [fun a s -> ...] to a closure of arity two for
// the same reason.  Present only for that shape.
template <class R, class... A> struct curried_entry {};
template <class R2, class B, class A> struct curried_entry<fn<R2(B)>, A> {
  using result2 = R2;
  using arg2 = B;
  R2 (*const invoke2)(const void *, const A &, const B &);
};

// What every block of one signature starts with.  The entry points are
// function pointers rather than a vtable so the header is three words and
// the callable follows it directly.
//
// There are two ways in.  [invoke] takes arguments the caller hands over,
// to be moved into the callable's parameters.  [invoke_ref] takes arguments
// the caller keeps, by [const &]: a callable whose parameters are [const &]
// reads them where they are, and one that takes them by value copies them
// once, in its own parameter.  Through a single by-value entry every
// argument the caller kept -- a field of a node, a loop's state -- was
// copied at the call whatever the callable did with it.
template <class R, class... A>
struct block : shared_block, curried_entry<R, A...> {
  R (*const invoke)(const block *, A &&...);
  R (*const invoke_ref)(const block *, const A &...);
};

// The C++ type of Rocq's [unit]: [std::monostate] where it is mapped, else
// the enumeration generated for it, whose one enumerator is [TT].
template <class R>
concept unit_type = std::is_same_v<R, std::monostate> ||
                    (std::is_enum_v<R> && requires { R::TT; });

// Whether [F] takes [A...] and answers what converts to [R].  A definition
// whose Rocq result is [unit] returns [void], as does a callback written so
// by hand; as an [fn] it answers the [unit].
template <class R, class F, class... A> consteval bool answers() {
  if constexpr (std::is_invocable_r_v<R, F, A...>)
    return true;
  else if constexpr (unit_type<R> && std::is_invocable_v<F, A...>)
    return std::is_void_v<std::invoke_result_t<F, A...>>;
  else
    return false;
}

// [std::invoke_r], which is C++23 -- the BDE flavour compiles as C++20 --
// for whatever [answers].
template <class R, class F, class... A> R invoke_as(F &&f, A &&...a) {
  if constexpr (std::is_void_v<R>)
    std::invoke(std::forward<F>(f), std::forward<A>(a)...);
  else if constexpr (!std::is_invocable_r_v<R, F, A...>) {
    std::invoke(std::forward<F>(f), std::forward<A>(a)...);
    return R{};
  }
  else
    return std::invoke(std::forward<F>(f), std::forward<A>(a)...);
}

struct build_closure {};

template <class F, class R, class... A>
struct holder : block<R, A...>,
                pool_detail::pooled<holder<F, R, A...>> {
  const F f;

  template <class G>
  explicit holder(G &&g)
      : block<R, A...>{{{}, &drop}, curried(), &call, &call_ref},
        f(std::forward<G>(g)) {}

  template <class Build>
  holder(build_closure, Build &&build)
      : block<R, A...>{{{}, &drop}, curried(), &call, &call_ref},
        f(std::forward<Build>(build)()) {}

  static constexpr curried_entry<R, A...> curried() {
    if constexpr (std::is_empty_v<curried_entry<R, A...>>)
      return {};
    else
      return {&call2<>};
  }
  // [f(a)(b)], the inner callable left as [f] made it.
  template <class E = curried_entry<R, A...>>
  static typename E::result2 call2(const void *b, const A &...a,
                                   const typename E::arg2 &x) {
    const F &f =
        static_cast<const holder *>(static_cast<const block<R, A...> *>(b))->f;
    return invoke_as<typename E::result2>(std::invoke(f, a...), x);
  }

  static R call(const block<R, A...> *b, A &&...a) {
    return invoke_as<R>(static_cast<const holder *>(b)->f,
                        std::forward<A>(a)...);
  }
  static R call_ref(const block<R, A...> *b, const A &...a) {
    const F &f = static_cast<const holder *>(b)->f;
    if constexpr (answers<R, const F &, const A &...>())
      return invoke_as<R>(f, a...);
    else
      // A parameter that wants a mutable argument gets its own copy.
      return invoke_as<R>(f, A(a)...);
  }
  static void drop(const void *b, pool_detail::thread_heap &h) noexcept {
    CRANE_FN_STAT(freed);
    holder::dispose(static_cast<const holder *>(static_cast<const shared_block *>(b)), h);
  }
};

// The block of a callable that holds nothing -- a lambda that captures
// nothing, a stateless function object: one per type and signature, made
// on first use and immortal, so every [fn] made from such a callable shares
// it and making one allocates nothing, as OCaml allocates a closed closure
// once, statically.  Its count is never written, so it is shared across
// threads under any count policy; it is allocated outside the thread heaps,
// so that no thread's exit takes it with it.
template <class D, class R, class... A, class G> const block<R, A...> *closed(G &&g) {
  using H = holder<D, R, A...>;
  static const block<R, A...> *const b = [&] {
    H *h = ::new (::operator new(sizeof(H))) H(std::forward<G>(g));
    h->rc.make_immortal();
    return static_cast<const block<R, A...> *>(h);
  }();
  return b;
}

// The signature a callable's own [operator()] states, for the deduction
// guide: the same rule [std::function]'s guide follows.
template <class M> struct sig_of {};
template <class R, class G, class... A>
struct sig_of<R (G::*)(A...) const> { using type = R(A...); };
template <class R, class G, class... A>
struct sig_of<R (G::*)(A...) const &> { using type = R(A...); };
template <class R, class G, class... A>
struct sig_of<R (G::*)(A...) const noexcept> { using type = R(A...); };
template <class R, class G, class... A>
struct sig_of<R (G::*)(A...) const & noexcept> { using type = R(A...); };
template <class R, class G, class... A>
struct sig_of<R (G::*)(A...)> { using type = R(A...); };
template <class R, class G, class... A>
struct sig_of<R (G::*)(A...) noexcept> { using type = R(A...); };

template <class T> struct is_std_function : std::false_type {};
template <class Sig>
struct is_std_function<std::function<Sig>> : std::true_type {};

// A Rocq function value means the same however its arrows are grouped, and
// Crane groups them two ways: flat where a declaration spells the type --
// [nat -> nat -> nat] as [fn<R(A, B)>] -- and curried where a type variable
// stands for it, as [fn<fn<R(B)>(A)>], since a signature that writes an arrow
// around a type variable takes its arguments one at a time.  A value crossing
// from one spelling to the other is the same function regrouped: [regroup]
// says whether a callable [F] reaches [R] from the arguments [A...] by some
// grouping, and [regrouped] is the callable that applies it so.
template <class... T> struct types {};

template <class R> struct fn_parts {
  static constexpr bool is_fn = false;
};
template <class R2, class... B> struct fn_parts<fn<R2(B...)>> {
  static constexpr bool is_fn = true;
  using result = R2;
  using args = types<B...>;
};

template <class F, class R, class Args> struct regroup;
template <class F, class R, class Args> struct regrouped;

template <class F, class R, class... A> struct regroup<F, R, types<A...>> {
  // [R] is itself a function: take its arguments as well, in one call.
  static consteval bool into_result() {
    if constexpr (fn_parts<R>::is_fn)
      return []<class... B>(types<B...>) {
        return regroup<F, typename fn_parts<R>::result, types<A..., B...>>::value;
      }(typename fn_parts<R>::args{});
    else
      return false;
  }
  // [F] takes fewer: apply it to the first, and the rest to what it returns.
  static consteval bool through_first() {
    if constexpr (sizeof...(A) >= 2)
      return []<class A0, class... As>(types<A0, As...>) {
        if constexpr (std::is_invocable_v<const F &, A0>)
          return regroup<std::invoke_result_t<const F &, A0>, R, types<As...>>::value;
        else
          return false;
      }(types<A...>{});
    else
      return false;
  }
  static consteval bool compute() {
    if constexpr (answers<R, const F &, A...>())
      return true;
    else if constexpr (into_result())
      return true;
    else
      return through_first();
  }
  static constexpr bool value = compute();
};

template <class F, class R, class... A> struct regrouped<F, R, types<A...>> {
  F f;
  R operator()(A... a) const {
    using G = regroup<F, R, types<A...>>;
    if constexpr (answers<R, const F &, A...>())
      return invoke_as<R>(f, std::move(a)...);
    else if constexpr (G::into_result())
      return [&]<class... B>(types<B...>) {
        return R([f = f, ... a = std::move(a)](B... b) {
          return regrouped<F, typename fn_parts<R>::result, types<A..., B...>>{f}(
              a..., std::move(b)...);
        });
      }(typename fn_parts<R>::args{});
    else
      return [&]<class A0, class... As>(A0 &&a0, As &&...as) {
        using H = std::invoke_result_t<const F &, A0>;
        return regrouped<H, R, types<std::remove_cvref_t<As>...>>{
            std::invoke(f, std::forward<A0>(a0))}(std::forward<As>(as)...);
      }(std::move(a)...);
  }
};

} // namespace fn_detail

template <class Sig> class fn;

template <class R, class... A> class fn<R(A...)> {
  using block = fn_detail::block<R, A...>;
  const block *p_ = nullptr;

public:
  // A copy is a refcount bump (see field.h), and the value is one counted
  // word: null or the address of a [shared_block] (see obj.h).
  using crane_cheap_copy = void;
  using crane_counted_word = void;

private:
  void retain() const noexcept {
    if (p_) {
      p_->retain();
      CRANE_FN_STAT(shared);
    }
  }
  void release() const noexcept {
    if (p_)
      p_->release();
  }

public:
  using result_type = R;

  fn() noexcept = default;
  fn(std::nullptr_t) noexcept {}

  // Any callable that can be called through a [const] reference with these
  // arguments, and whose result converts to [R]: the same set
  // [std::function] accepts, less the callables that mutate themselves, and
  // one returning [void] where [R] is [unit] ([fn_detail::answers]).
  //
  // Separate conjuncts, checked in order: a type that is not callable at all
  // stops at the second, before its copy constructor is asked about -- which
  // for a type holding an [fn] would be the question being answered.
  template <class F, class D = std::decay_t<F>>
    requires(!std::is_same_v<D, fn>) &&
            (fn_detail::answers<R, const D &, A...>()) &&
            (std::is_copy_constructible_v<D>)
  fn(F &&f) {
    // A null function pointer, or an empty [std::function], is an empty
    // [fn], as [std::function] has it.
    if constexpr (std::is_pointer_v<D> || std::is_member_pointer_v<D> ||
                  fn_detail::is_std_function<D>::value)
      if (!f)
        return;
    if constexpr (std::is_empty_v<D>) {
      p_ = fn_detail::closed<D, R, A...>(std::forward<F>(f));
      CRANE_FN_STAT(closed);
    } else {
      p_ = new fn_detail::holder<D, R, A...>(std::forward<F>(f));
      CRANE_FN_STAT(made);
    }
  }

#ifndef CRANE_STRICT_ARITY
  // The same function with its arrows grouped otherwise -- a curried value
  // reaching a flat slot, or a flat one a curried slot; see
  // [fn_detail::regroup].  Generated code writes such a crossing itself, as
  // [crane::regroup<Into>(f)]; this conversion is the safety net for one it
  // missed, and [CRANE_STRICT_ARITY], which the test suite compiles with,
  // takes it away so that a missed crossing does not compile.
  template <class F, class D = std::decay_t<F>>
    requires(!std::is_same_v<D, fn>) &&
            (!fn_detail::answers<R, const D &, A...>()) &&
            (fn_detail::regroup<D, R, fn_detail::types<A...>>::value) &&
            (std::is_copy_constructible_v<D>)
  fn(F &&f)
      : fn(fn_detail::regrouped<D, R, fn_detail::types<A...>>{std::forward<F>(f)}) {}
#endif

  template <class Build> static fn from_factory(Build &&build) {
    using F = std::invoke_result_t<Build>;
    fn out;
    out.p_ = new fn_detail::holder<F, R, A...>(
        fn_detail::build_closure{}, std::forward<Build>(build));
    CRANE_FN_STAT(made);
    return out;
  }

  fn(const fn &o) noexcept : p_(o.p_) { retain(); }
  fn(fn &&o) noexcept : p_(std::exchange(o.p_, nullptr)) {}
  // [o] may be owned by the closure this one releases, so its pointer is
  // read before anything is released.
  fn &operator=(const fn &o) noexcept {
    fn copy(o);
    swap(copy);
    return *this;
  }
  fn &operator=(fn &&o) noexcept {
    fn taken(std::move(o));
    swap(taken);
    return *this;
  }
  fn &operator=(std::nullptr_t) noexcept {
    release();
    p_ = nullptr;
    return *this;
  }
  ~fn() { release(); }

  // [crane::make_immortal]: the closure's block kept for the rest of the
  // program -- a constant ([crane::immortal]).  What it captured is
  // reached only through it, by calls, which leave the counts alone.
  void make_immortal() const noexcept {
    if (p_) p_->rc.make_immortal();
  }

  // [crane::release_into]: the closure released into [h], this one empty.
  void release_into(pool_detail::thread_heap &h) noexcept {
    if (p_) p_->release_into(h);
    p_ = nullptr;
  }

  // Arguments the caller keeps go in by reference; arguments it gives up
  // are moved.  Where a parameter type is itself a reference the two
  // coincide, and only the first exists.
  R operator()(const A &...a) const {
    if (!p_)
      throw std::bad_function_call();
    CRANE_FN_STAT(calls);
    return p_->invoke_ref(p_, a...);
  }
  R operator()(A &&...a) const
    requires((!std::is_reference_v<A>) && ...) && (sizeof...(A) > 0)
  {
    if (!p_)
      throw std::bad_function_call();
    CRANE_FN_STAT(calls);
    return p_->invoke(p_, std::forward<A>(a)...);
  }

  template <class R2, class B, class A0>
  friend R2 apply2(const fn<fn<R2(B)>(A0)> &f, const std::type_identity_t<A0> &a,
                   const std::type_identity_t<B> &b);

  explicit operator bool() const noexcept { return p_ != nullptr; }
  friend bool operator==(const fn &f, std::nullptr_t) noexcept {
    return f.p_ == nullptr;
  }
  void swap(fn &o) noexcept { std::swap(p_, o.p_); }
};

// [f(a)(b)].  Through an [fn] whose result is an [fn], by the entry that
// leaves the intermediate callable unboxed; anything else is applied twice.
namespace fn_detail {
template <class F> struct is_curried_fn : std::false_type {};
template <class R2, class B, class A0>
struct is_curried_fn<fn<fn<R2(B)>(A0)>> : std::true_type {};
} // namespace fn_detail

template <class F, class X, class Y>
  requires(!fn_detail::is_curried_fn<F>::value)
decltype(auto) apply2(const F &f, X &&a, Y &&b) {
  return f(std::forward<X>(a))(std::forward<Y>(b));
}
template <class R2, class B, class A0>
R2 apply2(const fn<fn<R2(B)>(A0)> &f, const std::type_identity_t<A0> &a,
          const std::type_identity_t<B> &b) {
  if (!f.p_)
    throw std::bad_function_call();
  CRANE_FN_STAT(calls);
  return f.p_->invoke2(f.p_, a, b);
}

// [f] as the function type [Into], its arrows grouped as [Into] groups them:
// the crossing generated code writes where a value spelled at one arrow site
// reaches a slot spelled at another ([fn_detail::regroup]).
template <class Into, class F> Into regroup(F &&f) {
  using P = fn_detail::fn_parts<Into>;
  return Into(fn_detail::regrouped<std::decay_t<F>, typename P::result, typename P::args>{
      std::forward<F>(f)});
}

// [std::bind_front], for a generic lambda's leading arguments.  Not the
// standard one: libstdc++ 14.2 computes its call operator's result through
// [std::forward_like], whose deduced return type clang cannot use there, so
// it is callable with nothing and converts to no [fn].  Called through a
// [const] reference, as [fn] calls what it holds, and only with what [F]
// takes, so that [fn_detail::answers] can ask.
namespace fn_detail {
template <class F, class... B> struct bound_front {
  F f;
  std::tuple<B...> b;
  template <class... A>
    requires std::is_invocable_v<const F &, const B &..., A...>
  std::invoke_result_t<const F &, const B &..., A...> operator()(A &&...a) const {
    return std::apply(
        [&](const B &...bs) -> std::invoke_result_t<const F &, const B &..., A...> {
          return std::invoke(f, bs..., std::forward<A>(a)...);
        },
        b);
  }
};
} // namespace fn_detail

template <class F, class... B>
fn_detail::bound_front<std::decay_t<F>, std::decay_t<B>...> bind_front(F &&f,
                                                                      B &&...b) {
  return {std::forward<F>(f), {std::forward<B>(b)...}};
}

template <class R, class... A> fn(R (*)(A...)) -> fn<R(A...)>;
template <class F>
fn(F) -> fn<typename fn_detail::sig_of<decltype(&F::operator())>::type>;

// Keep small closures inline. Construct a wide closure directly in its
// shared block, so the caller does not retain a wide temporary on its stack.
template <class Build> auto compact_closure(Build &&build) {
  using F = std::invoke_result_t<Build>;
  if constexpr (sizeof(F) <= 128 || !requires { typename fn_detail::sig_of<decltype(&F::operator())>::type; }) {
    return std::forward<Build>(build)();
  } else {
    using Sig = typename fn_detail::sig_of<decltype(&F::operator())>::type;
    return fn<Sig>::from_factory(std::forward<Build>(build));
  }
}

CRANE_RC_POLICY_END

// Whether [T] is some [fn<...>]: the [std::function]-shaped type generated
// code writes for a function type.
template <class T> struct is_fn : std::false_type {};
template <class Sig> struct is_fn<fn<Sig>> : std::true_type {};

} // namespace crane
