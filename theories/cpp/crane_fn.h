// Copyright 2025 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// Runtime helper for storing a concrete callable into a type-erased
// [crane::obj] field.
#pragma once
#include "obj.h"
#include <any>
#include <concepts>
#include <cstddef>
#include <functional>
#include <memory>
#include <optional>
#include <tuple>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>
#include "fn.h"
//
// When a value-dependent function type is erased to [crane::obj], the
// application site reads the callable back with
// [crane::any_cast<crane::fn<crane::obj(crane::obj...)>>], so the construction
// site must store that same canonical representation rather than the raw
// closure (otherwise [any_cast] throws [std::bad_any_cast]).
//
// [crane_raw] extracts a raw pointer from either a std::shared_ptr<T> (via
// .get()) or an already-raw T* (identity), chosen by overload resolution.
// Loopify's iterative-loop rewriting extracts a raw pointer from a recursive
// child field the same way regardless of whether that field is the default
// [std::shared_ptr<T>] representation or (under `Crane Arena`) already a raw
// [T*] -- so codegen need not track, at every extraction site, which
// representation a given field uses.
template <typename T> T *crane_raw(const std::shared_ptr<T> &p) noexcept {
  return p.get();
}

template <typename T> T *crane_raw(T *p) noexcept { return p; }

// Any other smart pointer with [get()] -- the BDE flavor's
// [bsl::shared_ptr], which this flavor-independent header cannot name.  The
// overloads above, and those the runtime headers add for their own
// pointers, are more specialised and win where they apply.
template <typename P>
auto crane_raw(const P &p) noexcept -> decltype(p.get()) {
  return p.get();
}

namespace crane {

// Child slots over [std::shared_ptr], the default pointer: how a factory
// fills a field holding a value of the inductive itself, as
// [crane::child_slot] does over [crane::rc] (rc.h).
//
// [shared_child_slot<T>] is the parameter type of such a field.  It is built
// from
//   - a value of [T]: boxed into a new cell, except that a value of a
//     constructor without fields shares one cell per constructor (per thread,
//     never freed): all such values are equal, nothing mutates a cell it does
//     not own alone, and OCaml spells them as immediates;
//   - a [shared_child_ref<T>], made by [crane::shared_child(p)] for a field
//     [p] read out of a matched value: the new node shares the cell [p]
//     points to, where copying the child into a new cell would allocate and
//     bump the counts of its own children.
// A [shared_child_ref] converts to [const T&] too, so it can stand wherever
// the child's value is expected.
template <typename T> struct shared_child_ref {
  const std::shared_ptr<T> &p;
  operator const T &() const noexcept { return *p; }
};

template <typename T> shared_child_ref<T> shared_child(const std::shared_ptr<T> &p) noexcept {
  return {p};
}

// Any other pointer -- [this], a raw pointer a loop walks with -- names no
// cell to share: the child is its value.
template <typename P> decltype(auto) shared_child(const P &p) noexcept { return *p; }

namespace shared_child_detail {

template <typename T>
concept variant_value = requires(const T &t) {
  std::variant_size<typename T::variant_t>::value;
  { t.v().index() } -> std::convertible_to<std::size_t>;
};

template <typename T, std::size_t I> const std::shared_ptr<T> &nullary_cell() {
  using Alt = std::variant_alternative_t<I, typename T::variant_t>;
  thread_local const std::shared_ptr<T> *cell = new std::shared_ptr<T>(std::make_shared<T>(Alt{}));
  return *cell;
}

template <typename T, std::size_t... Is>
std::shared_ptr<T> box(T &&v, std::index_sequence<Is...>) {
  using V = typename T::variant_t;
  const std::size_t i = v.v().index();
  std::shared_ptr<T> shared;
  // Only an alternative without fields is ever built from [{}]: the others
  // are not instantiated.
  auto try_one = [&]<std::size_t I>(std::integral_constant<std::size_t, I>) {
    if constexpr (std::is_empty_v<std::variant_alternative_t<I, V>>) {
      if (i == I) {
        shared = nullary_cell<T, I>();
        return true;
      }
    }
    return false;
  };
  (void)(try_one(std::integral_constant<std::size_t, Is>{}) || ...);
  if (shared) return shared;
  return std::make_shared<T>(std::move(v));
}

template <typename T> std::shared_ptr<T> box_child(T &&v) {
  if constexpr (variant_value<T>)
    return box(std::move(v), std::make_index_sequence<std::variant_size_v<typename T::variant_t>>{});
  else
    return std::make_shared<T>(std::move(v));
}

} // namespace shared_child_detail

template <typename T> class shared_child_slot {
public:
  shared_child_slot() : p_(shared_child_detail::box_child(T{})) {}
  shared_child_slot(shared_child_ref<T> c) noexcept : p_(c.p) {}
  shared_child_slot(T &&v) : p_(shared_child_detail::box_child(std::move(v))) {}
  shared_child_slot(const T &v) : p_(shared_child_detail::box_child(T(v))) {}
  // Anything else that converts to [T], once.
  template <typename U>
    requires(!std::is_same_v<std::remove_cvref_t<U>, T> &&
             !std::is_same_v<std::remove_cvref_t<U>, shared_child_ref<T>> &&
             std::is_constructible_v<T, U &&>)
  shared_child_slot(U &&u) : p_(shared_child_detail::box_child(T(std::forward<U>(u)))) {}

  // The cell, moved out: a slot is consumed by the factory it is passed to.
  std::shared_ptr<T> take() noexcept { return std::move(p_); }

private:
  std::shared_ptr<T> p_;
};

// Converting a value of a recursive inductive to another instantiation of it,
// S to D, in a loop: its nodes may be nested deeper than the stack is.  The
// constructor of D taking a [source_node<S>] converts one node, leaving empty
// the slots of its children that are themselves an S; [fill] is given a node
// built so and the one it was built from, and for each such child builds the
// child's node in its slot and [add]s it, for its own children to be filled
// in turn.
template <class S> struct source_node {
  const S &value;
};

template <class S> source_node<S> node_of(const S &value) noexcept { return {value}; }

// The nodes built whose children are not.  The last added is held apart, so
// that a list never allocates here.
template <class Entry> class node_stack {
  std::optional<Entry> last_;
  std::vector<Entry> rest_;

public:
  void push(Entry e) {
    if (last_) rest_.push_back(*last_);
    last_ = e;
  }
  std::optional<Entry> pop() {
    std::optional<Entry> e = last_;
    if (rest_.empty()) last_.reset();
    else {
      last_ = rest_.back();
      rest_.pop_back();
    }
    return e;
  }
};

template <class D, class S> struct pending_children : node_stack<std::pair<D *, const S *>> {
  template <class Slot, class Source> void add(const Slot &slot, const Source &source) {
    this->push({slot.get(), source.get()});
  }
};

template <class D, class S, class Fill> void convert_children(D &to, const S &from, Fill &&fill) {
  pending_children<D, S> pending;
  fill(to, from, pending);
  while (auto node = pending.pop()) fill(*node->first, *node->second, pending);
}

// The same over a mutual block, whose nodes are of several types: one [fill]
// for each inductive of it that holds children, and a node's own is found by
// its type when it is added.
template <class... Fills> struct block_fill : Fills... {
  using Fills::operator()...;
};

template <class Fill> class pending_block {
  struct entry {
    void *to;
    const void *from;
    void (*step)(void *, const void *, pending_block &);
  };
  Fill &fill_;
  node_stack<entry> nodes_;

public:
  explicit pending_block(Fill &fill) : fill_(fill) {}
  template <class Slot, class Source> void add(const Slot &slot, const Source &source) {
    push(slot.get(), source.get());
  }
  template <class D, class S> void push(D *to, const S *from) {
    // An inductive holding no child of the block is complete already.
    if constexpr (requires { fill_(*to, *from, *this); })
      nodes_.push({to, from, [](void *t, const void *f, pending_block &pending) {
                     pending.fill_(*static_cast<D *>(t), *static_cast<const S *>(f), pending);
                   }});
  }
  void run() {
    while (auto node = nodes_.pop()) node->step(node->to, node->from, *this);
  }
};

template <class D, class S, class... Fills>
void convert_block_children(D &to, const S &from, Fills &&...fills) {
  using fill = block_fill<std::remove_cvref_t<Fills>...>;
  fill all{std::forward<Fills>(fills)...};
  pending_block<fill> pending(all);
  pending.push(&to, &from);
  pending.run();
}

// ITree's rec and call in erased mode (theories/Monad/ITree.v).  rec body a
// runs body a, and answers each call event the body performs by running the
// body again: a call is a recursive call of the innermost rec whose calls
// take an A and return a B.  The handlers live on a stack per thread, so a
// rec is reentrant, and a call returns its result to the code after it.
//
// Calls are told apart by their types alone: a body that performs a call
// meant for an enclosing rec of the same A and B, from inside an inner one,
// reaches the inner one.

template <class A, class B> std::vector<std::function<B(A)> *> &rec_handlers() {
  thread_local std::vector<std::function<B(A)> *> handlers;
  return handlers;
}

// A call of the innermost rec taking an A and returning a B.
template <class A, class B> B rec_call(A a) {
  return (*rec_handlers<A, B>().back())(std::move(a));
}

// The body run on a, with its calls answered by the body.
template <class A, class B, class F> B rec(F &&body, A a) {
  std::function<B(A)> self = [&body](A x) -> B {
    if constexpr (std::is_void_v<std::invoke_result_t<F &, A>>) {
      body(std::move(x));
      return B{};
    } else {
      return body(std::move(x));
    }
  };
  auto &handlers = rec_handlers<A, B>();
  handlers.push_back(&self);
  struct pop {
    std::vector<std::function<B(A)> *> &handlers;
    ~pop() { handlers.pop_back(); }
  } guard{handlers};
  return self(std::move(a));
}

} // namespace crane

// Declared here, defined below: the generic-lambda branch of
// [crane_erase_fn] needs it to recover a concrete result from a callable
// whose own result is boxed.
template <class T> T crane_any_cast(const crane::obj &a);
template <class Dst, class Src> Dst crane_convert(Src &&src);

// [crane_erase_fn] adapts an arbitrary callable to
// [crane::fn<crane::obj(crane::obj...)>] and boxes the result into [crane::obj].
// Two cases:
//
//   * Concrete-signature callables (a named function, a monomorphic lambda,
//     etc.): [crane::fn] CTAD deduces the signature [R(A...)], and the
//     adapter unboxes each argument with [crane::any_cast<A>].
//
//   * Generic lambdas (e.g. [ [](const auto&){...} ], produced when a function's
//     domain is a value-dependent/abstract type erased to [crane::obj]): CTAD
//     cannot deduce a signature, so the callable is wrapped as a unary
//     [any -> any] adapter that forwards the boxed argument directly (a generic
//     lambda accepts the [crane::obj] as its [const auto&] parameter).
//
// Emitted as a global (like [ITree] in crane_itree.h) rather than in
// [namespace crane] so the extractor can reference it with a plain identifier.

// Unboxes a boxed argument for parameter type [A], unless [A] is itself
// [crane::obj] — a declared-erased parameter (e.g. a value-dependent domain
// like [domty n]) already receives the boxed value as-is; any_cast-ing an
// [crane::obj] to [crane::obj] requires the *contained* value to itself be an
// [crane::obj] (double-boxed), which is not how erased-domain values are
// represented, and throws [std::bad_any_cast].
template <class A> decltype(auto) crane_erase_fn_unbox(crane::obj &as) {
  // [A] is taken from the callable's own signature, so it may be a reference
  // or const-qualified ([const crane::obj&] for a lambda that declares its
  // erased parameter by reference); the question is about the underlying
  // type.
  if constexpr (std::is_same_v<std::remove_cvref_t<A>, crane::obj>) {
    return (as);
  } else {
    // Tolerantly: a generated inductive is boxed at its all-[crane::obj]
    // instantiation (see [crane_convert]), and read here at the one the
    // callable declares.
    return crane_any_cast<std::remove_cvref_t<A>>(as);
  }
}

// The value a callable returning [void] -- a Rocq [unit] -- yields at [Ret].
// Erased, unit is boxed as [std::monostate], which is what a consumer opens;
// an empty [crane::obj] would hold nothing to open.
template <class Ret> Ret crane_unit_as() {
  if constexpr (std::is_same_v<Ret, crane::obj>)
    return crane::obj(std::monostate{});
  else
    return Ret{};
}

// [Ret] is the result type of the adapted callable: [crane::obj] when the
// consumer erases the result too, or a concrete type when only the arguments
// are erased (e.g. a higher-kinded class method taking
// [crane::fn<typename I::M(crane::obj)>]).  The signature [R(A...)] arrives as a
// tag, so the callable itself is captured as it is rather than first wrapped
// in an [fn] of its own.
template <class Ret, class R, class... A, class F>
crane::fn<Ret(std::conditional_t<true, crane::obj, A>...)>
crane_erase_fn_impl(crane::fn<R(A...)> *, F &&f) {
  return [f = std::forward<F>(f)](
             std::conditional_t<true, crane::obj, A>... as) -> Ret {
    if constexpr (std::is_void_v<R>) {
      f(crane_erase_fn_unbox<A>(as)...);
      return crane_unit_as<Ret>();
    } else {
      return crane_convert<Ret>(f(crane_erase_fn_unbox<A>(as)...));
    }
  };
}

// [crane_erase_fn] without a result type adapts a callable that is boxed
// whole into a [crane::obj].  Such a box is opened one argument at a time --
// [crane::fn<crane::obj(crane::obj)>], whatever the callable's arity, since
// nothing about a box says how many arguments it takes -- so a callable taking
// several is curried, each partial application boxed in turn.  With a result
// type, it adapts a callable to a slot that declares its signature, flat.
struct crane_boxed_fn {};

template <class Ret = crane_boxed_fn, class F> auto crane_erase_fn(F &&f);

template <class R, class A0, class... A, class F> auto crane_curry_head(F &&f) {
  return crane::fn<crane::obj(crane::obj)>(
      [f = std::forward<F>(f)](crane::obj a0) -> crane::obj {
        return crane::obj(crane_erase_fn(
            [f, x = std::remove_cvref_t<A0>(crane_erase_fn_unbox<A0>(a0))](
                A... as) -> R { return f(x, std::forward<A>(as)...); }));
      });
}

template <class R, class... A, class F>
auto crane_curry_boxed(crane::fn<R(A...)> *, F &&f) {
  if constexpr (sizeof...(A) < 2)
    return crane_erase_fn<crane::obj>(std::forward<F>(f));
  else
    return crane_curry_head<R, A...>(std::forward<F>(f));
}

template <class Ret, class F> auto crane_erase_fn(F &&f) {
  if constexpr (std::is_same_v<Ret, crane_boxed_fn>) {
    if constexpr (requires { crane::fn{f}; })
      return crane_curry_boxed(static_cast<decltype(crane::fn{f}) *>(nullptr),
                               std::forward<F>(f));
    else
      return crane_erase_fn<crane::obj>(std::forward<F>(f));
  } else if constexpr (requires { crane::fn{f}; }) {
    return crane_erase_fn_impl<Ret>(
        static_cast<decltype(crane::fn{f}) *>(nullptr), std::forward<F>(f));
  } else if constexpr (!requires { f(std::declval<crane::obj>()); }) {
    // Not callable at all: the value only *might* have been a function
    // (its Rocq type was a variable), so there is nothing to erase.
    return std::forward<F>(f);
  } else {
    return crane::fn<Ret(crane::obj)>(
        [f = std::forward<F>(f)](crane::obj a) -> Ret {
          if constexpr (std::is_void_v<decltype(f(a))>) {
            f(a);
            return crane_unit_as<Ret>();
          } else if constexpr (std::is_same_v<std::decay_t<decltype(f(a))>,
                                              crane::obj>) {
            // A generic lambda over an erased domain hands back whatever it
            // was given, still boxed; a slot that kept a concrete result
            // ([crane::fn<uint64_t(crane::obj)>]) needs it unboxed, not
            // converted.
            return crane_any_cast<Ret>(f(a));
          } else {
            return Ret(f(a));
          }
        });
  }
}

// [crane_erase_fn<Ret>(F)] for a global -- a function, or a constant -- made
// once and shared: the adapter of a value that never changes is itself one,
// and building it at every use cost an allocation each time a subevent was
// injected.  Per thread, as the [fn]'s count may not be atomic; and never
// freed, so that no thread's exit runs after the heap it came from.
template <auto &F, class Ret = crane_boxed_fn> const auto &crane_erase_global() {
  static thread_local const auto *f = new auto(crane_erase_fn<Ret>(F));
  return *f;
}

// Runtime helper for calling a genuinely-concrete callable [f] with
// arguments that may be boxed as [crane::obj] even though [f] does not accept
// [crane::obj] directly.
//
// This arises when a value-dependent parameter (e.g. a functor's abstract
// [S.sem a]) is destructured from a type-erased carrier (a [std::pair<any,
// any>] built for a generic domain), so the resulting value is statically
// [crane::obj] at the call site.  The callee [f], however, is only concrete at
// C++ template instantiation time (e.g. a functor parameter deduced from a
// caller-supplied lambda with a concrete signature like
// [bool(std::string, std::string)]).  Crane cannot know at OCaml translation
// time whether [f] will end up generic (accepts [crane::obj] as-is) or
// concrete (needs each boxed argument unwrapped with
// [crane::any_cast<ParamType>]), so the decision is deferred to C++ via
// [crane::fn] CTAD, same trick as [crane_erase_fn].
template <class Sig, std::size_t I> struct crane_fn_param;
template <class R, class... P, std::size_t I>
struct crane_fn_param<crane::fn<R(P...)>, I> {
  using type = std::tuple_element_t<I, std::tuple<P...>>;
};

template <class Sig, std::size_t I, class A>
decltype(auto) crane_call_erased_unbox(A &&a) {
  using T = typename crane_fn_param<Sig, I>::type;
  if constexpr (std::is_same_v<std::decay_t<A>, crane::obj> &&
                !std::is_same_v<std::decay_t<T>, crane::obj>) {
    return crane::any_cast<T>(std::forward<A>(a));
  } else {
    return std::forward<A>(a);
  }
}

template <class F, class... Args, std::size_t... I>
decltype(auto) crane_call_erased_dispatch(std::index_sequence<I...>, F &&f,
                                           Args &&...args) {
  using Sig = decltype(crane::fn{f});
  return f(crane_call_erased_unbox<Sig, I>(std::forward<Args>(args))...);
}

template <class F, class... Args>
decltype(auto) crane_call_erased(F &&f, Args &&...args) {
  if constexpr (requires { crane::fn{f}; }) {
    return crane_call_erased_dispatch(std::index_sequence_for<Args...>{},
                                       std::forward<F>(f),
                                       std::forward<Args>(args)...);
  } else {
    return f(std::forward<Args>(args)...);
  }
}

// Detects [std::pair<X, Y>] specializations so [crane_any_cast] can recurse
// into pair components (see below).
template <class T> struct crane_is_pair : std::false_type {};
template <class X, class Y>
struct crane_is_pair<std::pair<X, Y>> : std::true_type {};
template <class T> struct crane_is_optional : std::false_type {};
template <class X>
struct crane_is_optional<std::optional<X>>
    : std::bool_constant<!std::is_same_v<X, crane::obj>> {};

// [T] with every type argument [crane::obj]: the instantiation code that
// erases a type's parameters builds its values at.  Only for a generated
// inductive -- a [variant_t] carrier, which converts from any instantiation of
// itself -- since respelling an arbitrary template's arguments need not name a
// valid type ([std::vector<X, std::allocator<X>>]).
template <class T> struct crane_all_any {};
template <template <class...> class C, class... A>
  requires requires { typename C<A...>::variant_t; }
struct crane_all_any<C<A...>> {
  using type = C<std::conditional_t<true, crane::obj, A>...>;
};
// A pair, too, is boxed with each component boxed in turn: the shape
// [crane_any_cast] reads a pair at when its components were erased.
template <class X, class Y> struct crane_all_any<std::pair<X, Y>> {
  using type = std::pair<crane::obj, crane::obj>;
};

// [T] erased the way a constructor built for a box erases its type arguments
// (the code generator's [index_erase_type]): the structure of each argument
// that is a generated inductive or a [std::optional] is kept, and every other
// leaf is [crane::obj].  [Sum<List<uint64_t>, bool>] built where its type was
// erased is a [Sum<List<crane::obj>, crane::obj>], not the all-[crane::obj]
// [Sum<crane::obj, crane::obj>].
template <class T> struct crane_leaf_erased {
  using type = crane::obj;
};
template <template <class...> class C, class... A>
  requires requires { typename C<A...>::variant_t; }
struct crane_leaf_erased<C<A...>> {
  using type = C<typename crane_leaf_erased<A>::type...>;
};
template <class A> struct crane_leaf_erased<std::optional<A>> {
  using type = std::optional<typename crane_leaf_erased<A>::type>;
};

// A flat generated inductive ([Prod], a single-constructor struct with no
// [variant_t]), recognised by the [clone] every generated struct declares,
// and the shape a constructor built for a box erases it to: its type
// arguments as [crane_leaf_erased] erases them.  Read only
// ([crane_flat_from_box]), never used to box or to convert.
template <class T>
concept crane_flat_inductive = requires(const T &c) {
  { c.clone() } -> std::same_as<T>;
} && !requires { typename T::variant_t; };
template <class T> struct crane_flat_erased {
  using type = T;
};
template <template <class...> class C, class... A>
  requires(sizeof...(A) > 0 && crane_flat_inductive<C<A...>>)
struct crane_flat_erased<C<A...>> {
  using type = C<typename crane_leaf_erased<A>::type...>;
};

// A callable boxed whole ([crane_erase_fn] without a result type) is a
// [crane::fn<crane::obj(crane::obj)>] taking its arguments one at a time,
// each partial application boxed in turn.  Read at a signature [R(A...)], it
// is called through an adapter that boxes each argument, opens each partial
// application, and recovers the result at [R].
template <class T> struct crane_boxed_callable {
  static constexpr bool reads = false;
};
template <class R, class... A> struct crane_boxed_callable<crane::fn<R(A...)>> {
  static constexpr bool reads = sizeof...(A) > 0 &&
                                !std::is_same_v<crane::fn<R(A...)>,
                                                crane::fn<crane::obj(crane::obj)>>;
  static crane::fn<R(A...)> from(crane::fn<crane::obj(crane::obj)> g) {
    return [g = std::move(g)](A... as) -> R {
      crane::obj r;
      crane::fn<crane::obj(crane::obj)> step = g;
      std::size_t i = 0;
      ((r = step(crane::obj(std::remove_cvref_t<A>(as))),
        ++i < sizeof...(A)
            ? (void)(step = crane::any_cast<crane::fn<crane::obj(crane::obj)>>(r))
            : (void)0),
       ...);
      return crane_any_cast<R>(r);
    };
  }
};

// [crane::any_cast<T>], generalized to recover a pair [T = std::pair<X, Y>]
// whose components were themselves boxed independently as
// [std::pair<crane::obj, crane::obj>] rather than stored directly as a concrete
// [std::pair<X, Y>].
//
// A value-dependent pair/tuple flowing through an erased ([crane::obj]) slot
// (e.g. a grammar action's tuple-typed result, built up one component at a
// time via nested destructuring whose own component types cannot be
// statically resolved at that construction site — see
// [gen_expr_custom_cons] in translation.ml) is erased ONE COMPONENT AT A
// TIME: each component is stored as plain [crane::obj], giving
// [std::pair<crane::obj, crane::obj>] boxed into the outer [crane::obj]. A
// consumer that knows the pair's true concrete element type [T] (e.g. from
// a declared record field like [list (string * nat)]) must therefore
// recover it by unboxing each component individually, not by taking a
// direct [crane::any_cast<T>] of the whole pair (which throws
// [std::bad_any_cast] because the boxed value is [pair<any,any>], not
// [pair<X,Y>]).
template <class T> std::optional<T> crane_flat_from_box(const crane::obj &a);

template <class T> T crane_any_cast(const crane::obj &a) {
  if constexpr (std::is_same_v<T, crane::obj>) {
    // The target may be a dependent associated type that resolves to
    // [crane::obj] itself (a type-class instance with a fully erased carrier).
    // Casting [any] to [any] is the identity, not an unwrap.
    return a;
  } else if constexpr (crane_boxed_callable<T>::reads) {
    if (auto *p = crane::any_cast<T>(&a))
      return *p;
    return crane_boxed_callable<T>::from(
        crane::any_cast<crane::fn<crane::obj(crane::obj)>>(a));
  } else if constexpr (crane_is_optional<T>::value) {
    // An optional built for a box holds its element boxed
    // ([std::optional<crane::obj>]); it is read element-wise, as a pair is.
    if (auto *p = crane::any_cast<T>(&a))
      return *p;
    using X = typename T::value_type;
    const auto &boxed = crane::any_cast<const std::optional<crane::obj> &>(a);
    if (!boxed.has_value())
      return T();
    return T(crane_any_cast<X>(*boxed));
  } else if constexpr (crane_is_pair<T>::value) {
    if (auto *p = crane::any_cast<T>(&a)) {
      return *p;
    }
    using X = typename T::first_type;
    using Y = typename T::second_type;
    const auto &boxed = crane::any_cast<const std::pair<crane::obj, crane::obj> &>(a);
    return T(crane_any_cast<X>(boxed.first), crane_any_cast<Y>(boxed.second));
  } else {
    // A value built where the type's parameters were erased -- a category
    // over families at [obj := Type -> Type] builds [Sum1<any, any, any>] --
    // is read at the instantiation the position states, through the
    // converting constructor.
    if constexpr (requires { typename crane_all_any<T>::type; }) {
      using E = typename crane_all_any<T>::type;
      if constexpr (!std::is_same_v<E, T> &&
                    std::is_constructible_v<T, const E &>) {
        if (auto *p = crane::any_cast<E>(&a)) {
          return T(*p);
        }
        // Another instantiation boxed as itself, readable at [E]; at [T]
        // itself, it is read as it is.
        if (auto *p = crane::any_cast<T>(&a))
          return *p;
        if (a.template reads_erased_as<E>())
          return T(a.template read_erased<E>());
        // Built for a box at the shape its arguments erase to, each
        // argument's own structure kept.
        using L = typename crane_leaf_erased<T>::type;
        if constexpr (!std::is_same_v<L, E> && !std::is_same_v<L, T> &&
                      std::is_constructible_v<T, const L &>) {
          if (auto *p = crane::any_cast<L>(&a))
            return T(*p);
        }
      }
    }
    // A flat generated inductive built for a box ([Prod<crane::obj,
    // crane::obj>] for the [nat * nat] a family indexed by a value erased)
    // is read at the instantiation the position states, field by field
    // ([crane_flat_from_box]).
    if constexpr (crane_flat_inductive<T>) {
      if (auto *p = crane::any_cast<T>(&a))
        return *p;
      if (auto r = crane_flat_from_box<T>(a))
        return std::move(*r);
    }
    return crane::any_cast<T>(a);
  }
}

// A value that was never boxed -- what a callable the callee deduces returns
// at its caller's own type, a closure where the erased signature says
// [crane::obj] -- is converted to [T], not unboxed.
template <class T, class S>
  requires(!std::is_same_v<std::remove_cvref_t<S>, crane::obj> &&
           std::is_constructible_v<T, S &&>)
T crane_any_cast(S &&s) {
  return T(std::forward<S>(s));
}

// Converts a type-erased sequence container (element type [crane::obj], e.g. a
// [std::deque<crane::obj>] produced when a value-dependent list is erased) into a
// concrete-element container [Dst] by [crane::any_cast]-ing each element.
//
// This is the container analogue of the element-converting constructor that
// Crane's own [List<A>] carries: [std::deque]/[std::vector] and other mapped
// containers have no such ctor, so an erased list leaf forwarded into a
// consumer whose parameter has a concrete element type (e.g.
// [triples_le_max(const std::deque<rgb>&)]) needs its elements unboxed here.
//
// Each element is either already of the destination element type (passed
// through) or a [crane::obj] holding it (unboxed with [crane_any_cast], which
// also recovers pair-typed elements whose components were boxed
// independently -- see [crane_any_cast] above).
// Detects a "box-like" element (e.g. immer::box<U>): has a value_type, a
// .get(), and is constructible from its value_type. Used so an erased element
// (crane::obj holding U or pair<any,any>) is unboxed to U and *re-boxed*, rather
// than any_cast directly to box<U> (which throws).
template <class T, class = void>
struct crane_is_boxlike : std::false_type {};
template <class T>
struct crane_is_boxlike<
    T, std::void_t<typename T::value_type,
                   decltype(std::declval<const T &>().get())>> {
  using U = typename T::value_type;
  static constexpr bool value = std::is_constructible_v<T, U>;
  // A `Boxed Element` wrapper (e.g. immer::box<U>) must convert implicitly
  // both ways -- constructible from U, and convertible back via .get() (or
  // an equivalent `operator const U&()`) -- because Crane's cons/match
  // codegen for boxed elements relies on these conversions happening
  // implicitly rather than emitting explicit wrap/unwrap calls (see
  // ~/crane/WRAP.md section 2.1). A wrapper satisfying `value_type`+`.get()`
  // but failing either direction is misconfigured; fail loudly here instead
  // of producing a confusing error downstream.
  static_assert(
      value &&
          std::is_convertible_v<decltype(std::declval<const T &>().get()), U>,
      "Crane Boxed Element wrapper must convert implicitly both ways to/from "
      "its bare element type: constructible from the element, and its "
      ".get() must convert to the element type.");
};

// The hook a carrier that is not a container uses to say how it is read at
// another element type.  A [std::shared_ptr<ITree<A>>] is the case that needs
// it: the element type is real but there is nothing to walk, so the carrier
// itself has to supply the conversion.  Found by argument-dependent lookup on
// the tag, so a header that defines a carrier declares it alongside, and this
// one need not know the carrier exists.
template <class T> struct crane_tag {};

// Walks [src] into a [Dst], each element through [convert]: a container
// built from a range, one appended to in place or by value, or a carrier
// holding at most one element.
template <class Dst, class Src, class Convert>
Dst crane_container_walk(Src &&src, Convert &&_convert) {
  using Elt = typename Dst::value_type;
  // A carrier holding at most one element (std::optional) is not a range, so
  // no walk reaches its element: convert the contained value, if any.
  if constexpr (!requires(Src &_s) { _s.begin(); } &&
                requires(const Src &_s) {
                  _s.has_value();
                  *_s;
                }) {
    if (!src.has_value())
      return Dst();
    return Dst(_convert(*src));
  } else
  // Fast path for containers that build in one shot from a range (e.g. the
  // cons-list crane::list, where repeated push_back would each rebuild the spine
  // and make this O(n^2)): convert into a temp buffer, then a single O(n)
  // from_range construction.
  if constexpr (requires(Elt *_p) { Dst::from_range(_p, _p); }) {
    std::vector<Elt> _tmp;
    for (auto &&_e : src)
      _tmp.push_back(_convert(_e));
    return Dst::from_range(_tmp.begin(), _tmp.end());
  } else {
    Dst dst;
    for (auto &&_e : src) {
      Elt _elt = _convert(_e);
      // Mutable STL-like containers (deque/vector) append in place; immutable
      // persistent containers (e.g. immer::flex_vector) return a new value from
      // push_back, so reassign instead.
      if constexpr (requires(Dst d, Elt v) { d.insert(d.end(), v); }) {
        dst.insert(dst.end(), std::move(_elt));
      } else {
        dst = std::move(dst).push_back(std::move(_elt));
      }
    }
    return dst;
  }
}

template <class Dst, class Src> Dst crane_container_cast_impl(Src &&src) {
  using Elt = typename Dst::value_type;
  auto _convert = [](auto &&_e) -> Elt {
    if constexpr (std::is_same_v<std::decay_t<decltype(_e)>, Elt>)
      return _e;
    // The other direction: a concrete element going INTO an erased carrier
    // ([std::optional<Nat>] handed to a dictionary method declared over
    // [std::optional<crane::obj>]).  Boxing is the conversion; nothing is cast
    // out.
    else if constexpr (std::is_same_v<Elt, crane::obj>)
      return crane::obj(_e);
    else if constexpr (crane_is_boxlike<Elt>::value) {
      using U = typename Elt::value_type;
      const crane::obj &_a = _e; // box<any> -> const any&, or any -> any
      return Elt(crane_any_cast<U>(_a));
    } else
      return crane_any_cast<Elt>(_e);
  };
  return crane_container_walk<Dst>(std::forward<Src>(src), _convert);
}

template <class Dst, class Src> Dst crane_container_cast(Src &&src) {
  // Reading a carrier at the element type it already has is the identity, and
  // saying so here is what makes the cast usable on a carrier that is not a
  // container: [Box<crane::obj>] has neither [value_type] nor [begin], so the
  // walk below would not compile even though there is nothing to walk.  The
  // same shortcut [crane_convert] takes, for the same reason.
  if constexpr (std::is_same_v<Dst, std::remove_cvref_t<Src>>)
    return std::forward<Src>(src);
  else if constexpr (requires {
                  crane_cast_to(crane_tag<Dst>{}, std::forward<Src>(src));
                })
    return crane_cast_to(crane_tag<Dst>{}, std::forward<Src>(src));
  // The carrier already knows how to be read at the other element type: a
  // converting constructor, or a conversion function on an aggregate that
  // cannot have one.  That answer is exact, and it is the only one for a
  // carrier that is not a container -- the element walk below needs a
  // [value_type] that a record carrier does not have.
  //
  // Only where there is no element walk.  A container that has one already
  // reaches its elements through it, and the two routes can disagree on the
  // *value* rather than on whether they compile, so this must not move in
  // front of a route that works today.
  else if constexpr (!requires { typename Dst::value_type; } &&
                     std::is_constructible_v<Dst, Src>)
    return Dst(std::forward<Src>(src));
  else
    return crane_container_cast_impl<Dst>(std::forward<Src>(src));
}

// The routes [crane_convert<Dst>] has from [Src], in the order it tries them.
// One function decides, and both the conversion and the question of whether
// there is one read its answer, so the two cannot drift apart.
enum class crane_route { identity, unbox, box_all_any, box_closure, hook, construct, walk, none };

template <class Dst, class Src> consteval crane_route crane_convert_route() {
  using S = std::remove_cvref_t<Src>;
  if constexpr (std::is_same_v<Dst, S>)
    return crane_route::identity;
  else if constexpr (std::is_same_v<S, crane::obj>)
    return crane_route::unbox;
  // Into a box, a generated inductive goes at the instantiation code that
  // erased its parameters reads it at -- the all-[crane::obj] one (see
  // [crane_all_any]) -- and a reader at a concrete instantiation recovers it
  // through [crane_any_cast]'s fallback.  A nested event [Sum1<BE, CE, X>]
  // inside an event already boxed at [Sum1<any, any, any>] is read by the
  // inner [case_] at the same shape.  A counted word (a shared variant) is
  // boxed as itself instead, and built at that instantiation, one level at a
  // time, only where something reads it there (see [crane::obj::viewed_as]).
  else if constexpr (std::is_same_v<Dst, crane::obj> &&
                     requires { typename crane_all_any<S>::type; })
    return crane_route::box_all_any;
  // Into a box, a closure goes in erased ([crane_erase_fn]): the shape every
  // reader of a boxed callable opens, [crane::fn<crane::obj(crane::obj)>] one
  // argument at a time, and that [crane_any_cast] recovers at a concrete
  // signature.  Boxed as itself, its type has no name a reader could cast
  // to -- a curried action whose result is a function returns a lambda.
  else if constexpr (std::is_same_v<Dst, crane::obj> && std::is_class_v<S> &&
                     !crane::is_fn<S>::value &&
                     !crane::fn_detail::is_std_function<S>::value &&
                     requires(const S &s) { crane::fn{s}; })
    return crane_route::box_closure;
  else if constexpr (requires(Src &&s) {
                       crane_cast_to(crane_tag<Dst>{}, std::forward<Src>(s));
                     })
    return crane_route::hook;
  else if constexpr (std::is_constructible_v<Dst, Src>)
    return crane_route::construct;
  else if constexpr (requires { typename Dst::value_type; })
    return crane_route::walk;
  else
    return crane_route::none;
}

// [*src], an [S], built at [E] in [dst]: what a reader at [E] of an [S] boxed
// as itself gets (see [crane::obj::viewed_as]).
template <class E, class S> void crane_view_at(const void *src, void *dst) {
  ::new (dst) E(*static_cast<const S *>(src));
}

// Whether [crane_convert<Dst>] has a route from [Src].  A generated
// converting constructor asks this before converting, because it is written
// for every field of every constructor and only the source's own constructor
// is ever reached -- a field of some other one may have no route at all, and
// saying so is not an error.
template <class Dst, class Src>
concept crane_convertible = crane_convert_route<Dst, Src>() != crane_route::none;

// The number of fields of an aggregate [T], up to six; 0 beyond.
struct crane_any_field {
  template <class F> operator F() const;
};
template <class T> consteval std::size_t crane_flat_arity() {
  using A = crane_any_field;
  if constexpr (requires { T{A{}, A{}, A{}, A{}, A{}, A{}}; })
    return 6;
  else if constexpr (requires { T{A{}, A{}, A{}, A{}, A{}}; })
    return 5;
  else if constexpr (requires { T{A{}, A{}, A{}, A{}}; })
    return 4;
  else if constexpr (requires { T{A{}, A{}, A{}}; })
    return 3;
  else if constexpr (requires { T{A{}, A{}}; })
    return 2;
  else if constexpr (requires { T{A{}}; })
    return 1;
  else
    return 0;
}

// The fields of an aggregate [v] of [N] fields, as a tuple of references.
template <std::size_t N, class V> auto crane_flat_tie(V &v) {
  if constexpr (N == 1) {
    auto &[a] = v;
    return std::tie(a);
  } else if constexpr (N == 2) {
    auto &[a, b] = v;
    return std::tie(a, b);
  } else if constexpr (N == 3) {
    auto &[a, b, c] = v;
    return std::tie(a, b, c);
  } else if constexpr (N == 4) {
    auto &[a, b, c, d] = v;
    return std::tie(a, b, c, d);
  } else if constexpr (N == 5) {
    auto &[a, b, c, d, e] = v;
    return std::tie(a, b, c, d, e);
  } else {
    auto &[a, b, c, d, e, f] = v;
    return std::tie(a, b, c, d, e, f);
  }
}

// Whether every field of [L] converts to the field of [T] at its position,
// both aggregates of [N] fields.
template <class T, class L, std::size_t N> consteval bool crane_flat_fields_convert() {
  using FT = decltype(crane_flat_tie<N>(std::declval<T &>()));
  using FL = decltype(crane_flat_tie<N>(std::declval<const L &>()));
  return []<std::size_t... I>(std::index_sequence<I...>) {
    return (crane_convertible<std::remove_cvref_t<std::tuple_element_t<I, FT>>,
                              std::tuple_element_t<I, FL>> &&
            ...);
  }(std::make_index_sequence<N>{});
}

// A flat generated inductive [T] read out of a box that holds it at the
// shape a constructor built for a box erases its type arguments to
// ([crane_leaf_erased]): each field converted to [T]'s, as [crane_convert]
// converts it.  Field by field rather than through the struct's own
// conversion function, which not every struct guards.  Empty where the box
// holds neither.
template <class T> std::optional<T> crane_flat_from_box(const crane::obj &a) {
  using L = typename crane_flat_erased<T>::type;
  constexpr std::size_t N = crane_flat_arity<T>();
  if constexpr (!std::is_same_v<L, T> && !std::is_same_v<L, crane::obj> &&
                std::is_aggregate_v<T> && std::is_aggregate_v<L> && N > 0 &&
                N == crane_flat_arity<L>()) {
    if constexpr (crane_flat_fields_convert<T, L, N>()) {
      if (auto *p = crane::any_cast<L>(&a)) {
        using FT = decltype(crane_flat_tie<N>(std::declval<T &>()));
        auto xs = crane_flat_tie<N>(*p);
        return [&]<std::size_t... I>(std::index_sequence<I...>) -> T {
          return T{crane_convert<std::remove_cvref_t<std::tuple_element_t<I, FT>>>(
              std::get<I>(xs))...};
        }(std::make_index_sequence<N>{});
      }
    }
  }
  return std::nullopt;
}

// A value reaching a slot spelled at another instantiation of its own type.
// Conversion is the ordinary answer; a carrier that cannot be constructed
// from itself at another element type answers through [crane_cast_to].
template <class Dst, class Src> Dst crane_convert(Src &&src) {
  constexpr crane_route route = crane_convert_route<Dst, Src>();
  if constexpr (route == crane_route::identity)
    return std::forward<Src>(src);
  else if constexpr (route == crane_route::unbox)
    return crane_any_cast<Dst>(src);
  else if constexpr (route == crane_route::box_all_any) {
    using S = std::remove_cvref_t<Src>;
    using E = typename crane_all_any<S>::type;
    // A counted word goes in as itself, readable at [E] (see
    // [crane::obj::viewed_as]): built there only if a reader asks for it
    // there.  Anything else is boxed at [E].
    if constexpr (!std::is_same_v<E, S> && crane::obj_detail::held_handle<S> &&
                  crane::obj_detail::held_handle<E> && std::is_constructible_v<E, const S &>)
      return crane::obj(crane::obj::viewed_as<E, &crane_view_at<E, S>>{}, std::forward<Src>(src));
    else if constexpr (!std::is_same_v<E, S> &&
                       crane_convert_route<E, const S &>() != crane_route::none)
      return crane::obj(crane_convert<E>(src));
    else
      return crane::obj(std::forward<Src>(src));
  } else if constexpr (route == crane_route::box_closure)
    return crane::obj(crane_erase_fn(std::forward<Src>(src)));
  else if constexpr (route == crane_route::hook)
    return crane_cast_to(crane_tag<Dst>{}, std::forward<Src>(src));
  else if constexpr (route == crane_route::construct)
    return Dst(std::forward<Src>(src));
  else if constexpr (route == crane_route::walk)
    return crane_container_cast_impl<Dst>(std::forward<Src>(src));
  else
    // No route: let the conversion itself be the diagnostic, rather than a
    // failure inside machinery the reader did not write.
    return Dst(std::forward<Src>(src));
}

// A value boxed at the shape the generic consumers of a value-indexed family
// ([den t]) read it at: every level boxed in turn, so a consumer that knows
// nothing but [crane::obj] at each level can open each level, and a reader
// at a concrete type still recovers it through [crane_any_cast].  Boxing does
// that for a generated inductive and for a pair (see [crane_all_any]); a
// mapped container -- the [std::deque] a [list] mapping makes -- is walked
// into the same container at [crane::obj] elements.
template <class T> struct crane_obj_elements {};
template <template <class...> class C, class T, class... R>
  requires requires { typename C<T, R...>::value_type; } &&
           (!std::is_same_v<C<T, R...>, std::basic_string<T, R...>>)
struct crane_obj_elements<C<T, R...>> {
  using type = C<crane::obj>;
};

template <class T> crane::obj crane_deep_box(const T &v) {
  if constexpr (requires { typename crane_obj_elements<T>::type; }) {
    using D = typename crane_obj_elements<T>::type;
    if constexpr (!std::is_same_v<D, T>)
      return crane::obj(
          crane_container_walk<D>(v, [](const auto &e) { return crane_deep_box(e); }));
    else
      return crane::obj(v);
  } else
    return crane_convert<crane::obj>(v);
}

// A composite carrier -- a Rocq carrier of the shape [fun T => (T * box T)] --
// is neither a range nor constructible from itself at another element type,
// because [std::pair]'s converting constructor asks each component to be
// constructible and an erased component needs a cast instead.  It is still
// read component-wise, so say that once here rather than special-casing pairs
// in the machinery above: this is the [crane_cast_to] hook a carrier uses to
// declare how it is read, and it is found by argument-dependent lookup.
template <class A, class B, class X, class Y>
std::pair<A, B> crane_cast_to(crane_tag<std::pair<A, B>>,
                              const std::pair<X, Y> &src) {
  return std::pair<A, B>(crane_convert<A>(src.first),
                         crane_convert<B>(src.second));
}

// [std::optional] is the opposite problem and needs the same hook.  It is
// constructible from an optional at another element type -- too readily:
// [std::optional<crane::obj>] takes a [std::optional<Nat>] through its
// value constructor, since [crane::obj] holds anything, and stores the whole
// optional in the box where the consumer expects the [Nat].  Say how it is
// really read, which is through the contained value if there is one.
template <class A, class X>
std::optional<A> crane_cast_to(crane_tag<std::optional<A>>,
                               const std::optional<X> &src) {
  if (!src.has_value())
    return std::optional<A>();
  return std::optional<A>(crane_convert<A>(*src));
}

// A function at another instantiation -- a continuation built where the
// result was erased, [crane::fn<Itree<crane::obj, crane::obj>(crane::obj)>],
// stored where it is [crane::fn<Itree<E, R>(crane::obj)>], or a method
// [crane::fn<uint64_t(uint64_t)>] stored where its argument is erased -- is
// read by converting what it is given into what it takes, and what it
// returns into what the reader wants.  An argument already at the type it is
// taken at passes through.
template <class B, class A> decltype(auto) crane_convert_arg(A &&a) {
  if constexpr (std::is_same_v<std::remove_cvref_t<A>, std::remove_cvref_t<B>>)
    return std::forward<A>(a);
  else
    return crane_convert<std::remove_cvref_t<B>>(std::forward<A>(a));
}

template <class R, class... A, class S, class... B>
  requires(sizeof...(A) == sizeof...(B))
crane::fn<R(A...)> crane_cast_to(crane_tag<crane::fn<R(A...)>>,
                                 const crane::fn<S(B...)> &src) {
  return [src](A... a) -> R {
    return crane_convert<R>(src(crane_convert_arg<B>(std::forward<A>(a))...));
  };
}

// A function whose arrows are grouped otherwise -- the curried
// [crane::fn<crane::fn<R(B)>(A)>] a type variable is spelled at, reaching the
// flat [crane::fn<R(A, B)>] a declaration writes, or the other way -- is read
// by regrouping it ([crane::regroup]).  Through this hook a container of
// functions converts element by element, as any [crane_convert] does.
template <class R, class... A, class S, class... B>
  requires(sizeof...(A) != sizeof...(B)) &&
          crane::fn_detail::regroup<crane::fn<S(B...)>, R,
                                    crane::fn_detail::types<A...>>::value
crane::fn<R(A...)> crane_cast_to(crane_tag<crane::fn<R(A...)>>,
                                 const crane::fn<S(B...)> &src) {
  return crane::regroup<crane::fn<R(A...)>>(src);
}
