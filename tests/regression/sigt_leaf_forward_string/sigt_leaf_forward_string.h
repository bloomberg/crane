#pragma once
/// @file

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <functional>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <variant>

template <typename A> struct List;
template <typename A, typename P> struct SigT;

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

template <typename M>
concept SEM = requires {
  typename M::idx;
  typename M::sem;
};

/// Same erased-pair-of-functions shape as sigt_prod_fn_any_lit_pair, but the
/// leaf value pulled out of the nested-pair destructure (\`v\`) is *forwarded
/// directly* into another function that expects a concrete mapped type
/// (\`std::string\`, via \`String.eqb\`) rather than just being consumed
/// opaquely. This mirrors XML.h's \`xmlnode(nm, ...)\` call, where \`nm\` is
/// pulled out of a nested \`std::any_cast\<std::pair\<std::any,std::any\>\>\>\`
/// chain but then handed to \`xmlnode\` (which expects \`std::string\`) with no
/// final \`std::any_cast\<std::string\>\`.
///
/// This used to fail to *compile*: \`eq\` is itself a functor parameter whose
/// domain (\`S.sem a\`) is abstract, so its C++ type is only concrete once the
/// generated template is instantiated with the caller-supplied \`String.eqb\`
/// lambda. Crane's \`any_cast\` insertion for call arguments only fires when
/// the callee's parameter type can be resolved to something concrete at
/// translation time (`MLmagic` + `expected_ty` threading); here it can't be
/// (the domain type resolves to \`std::any\`/\`Tany\` generically), so \`v\`
/// was
/// passed to \`eq\` raw, and \`eq\`'s concrete (non-generic) instantiation
/// rejected \`std::any\`. Fixed by routing such calls through the
/// \`crane_call_erased\` runtime helper (\`crane_fn.h\`), which uses
/// \`std::function\` CTAD — same trick as \`crane_erase_fn\` — to recover
/// \`eq\`'s
/// concrete parameter types at C++ instantiation time and \`any_cast\` each
/// boxed argument accordingly.
template <SEM S> struct Make {
  using dom = std::pair<crane::obj, std::monostate>;
  using prod2 = std::pair<typename S::idx, List<typename S::idx>>;
  using pred_ty = crane::obj;
  using act_ty = crane::obj;
  using psem = std::pair<pred_ty, act_ty>;
  using entry = SigT<prod2, psem>;

  static entry mk_entry(typename S::idx a,
                        crane::fn<bool(crane::obj, crane::obj)> eq) {
    return SigT<prod2, psem>::existt(
        std::make_pair(std::move(a), List<typename S::idx>::nil()),
        std::make_pair(
            crane::obj(crane_erase_fn([=](const auto &tup) {
              const auto &[v, _] =
                  crane::any_cast<std::pair<crane::obj, crane::obj>>(tup);
              return crane_call_erased(eq, v, v);
            })),
            crane::obj(crane_erase_fn([=](const auto &tup) {
              const auto &[v, _] =
                  crane::any_cast<std::pair<crane::obj, crane::obj>>(tup);
              return crane_call_erased(eq, v, v);
            }))));
  }

  template <typename F1>
  static bool run(const SigT<std::pair<typename S::idx, List<typename S::idx>>,
                             std::pair<crane::obj, crane::obj>> &e,
                  F1 &&arg) {
    const auto &[x0, a1] = e;
    const auto &[a, _] = x0;
    const auto &[f, _] = a1;
    if (crane::any_cast<bool>(
            crane::any_cast<crane::fn<crane::obj(crane::obj)>>(f)(
                std::make_pair(crane::obj(arg(a)),
                               crane::obj(std::monostate{}))))) {
      return true;
    }
    return false;
  }
};

struct Inst {
  using idx = std::monostate;
  using sem = std::string;
};

using M = Make<Inst>;
[[gnu::used]] inline const M::entry my_entry = M::mk_entry(
    std::monostate{},
    crane_erase_fn<bool>(
        [](std::string _x0, std::string _x1) -> bool { return _x0 == _x1; }));
Inst::sem my_arg(std::monostate _x);
bool check();
