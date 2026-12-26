#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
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

  template <typename U>
  explicit List(crane::source_node<List<U>> _node)
      : v_([&](const List<U> &_other) -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  List(const List<U> &_other) : List(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](List<A> &_to, const List<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename List<U>::Cons>(&_from.v())) {
            if (_src->l) {
              std::get<Cons>(_to.v_mut())
                  .l = std::make_shared<List<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Cons>(_to.v_mut()).l, _src->l);
            }
          }
        });
  }

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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

  template <typename U0, typename U1> operator SigT<U0, U1>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const A &>) {
                return crane_convert<U0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const P &>) {
                return crane_convert<U1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }

  A projT1() const {
    const auto &[a, _] = *this;
    return a;
  }
};

struct Val;
template <typename M>
concept SYM = requires {
  typename M::terminal;
  typename M::nonterminal;
  {
    M::t_eq_dec(std::declval<typename M::terminal>(),
                std::declval<typename M::terminal>())
  } -> std::same_as<bool>;
  {
    M::nt_eq_dec(std::declval<typename M::nonterminal>(),
                 std::declval<typename M::nonterminal>())
  } -> std::same_as<bool>;
  typename M::t_semty;
  typename M::nt_semty;
};

template <SYM Ty> struct DefsFn {
  struct symbol {
    // TYPES
    struct T {
      typename Ty::terminal a0;
    };

    struct NT {
      typename Ty::nonterminal a0;
    };

    using variant_t = std::variant<T, NT>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    symbol() {}

    explicit symbol(T _v) : v_(std::move(_v)) {}

    explicit symbol(NT _v) : v_(std::move(_v)) {}

    static symbol t(typename Ty::terminal a0) {
      return symbol(T{std::move(a0)});
    }

    static symbol nt(typename Ty::nonterminal a0) {
      return symbol(NT{std::move(a0)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename F, typename G>
    requires std::is_invocable_r_v<T1, F &, const typename Ty::terminal &> &&
             std::is_invocable_r_v<T1, G &, const typename Ty::nonterminal &>
  static T1 symbol_rect(F &&t, G &&nT, const symbol &s) {
    if (std::holds_alternative<typename symbol::T>(s.v())) {
      const auto &[t0] = std::get<typename symbol::T>(s.v());
      return t(t0);
    } else {
      const auto &[n] = std::get<typename symbol::NT>(s.v());
      return nT(n);
    }
  }

  template <typename T1, typename F, typename G>
  static T1 symbol_rec(F &&t, G &&nT, const symbol &s) {
    return symbol_rect<T1>(t, nT, s);
  }

  static bool symbol_eq_dec(const symbol &s1, const symbol &s2) {
    if (std::holds_alternative<typename symbol::T>(s1.v())) {
      const auto &[t] = std::get<typename symbol::T>(s1.v());
      if (std::holds_alternative<typename symbol::NT>(s2.v())) {
        return false;
      } else {
        const auto &[t0] = std::get<typename symbol::T>(s2.v());
        return Ty::t_eq_dec(t, t0);
      }
    } else {
      const auto &[n] = std::get<typename symbol::NT>(s1.v());
      if (std::holds_alternative<typename symbol::T>(s2.v())) {
        return false;
      } else {
        const auto &[n0] = std::get<typename symbol::NT>(s2.v());
        return Ty::nt_eq_dec(n, n0);
      }
    }
  }

  using symbol_semty = crane::obj;
  using tuple = crane::obj;
  using production = std::pair<typename Ty::nonterminal, List<symbol>>;
  using symbols_semty = tuple;
  using predicate_semty = crane::obj;
  using action_semty = crane::obj;
  using production_semty = std::pair<predicate_semty, action_semty>;
  using grammar_entry = SigT<production, production_semty>;
  using grammar = List<grammar_entry>;
  using sem_val = SigT<symbol, symbol_semty>;

  static std::optional<symbols_semty>
  assemble(const List<symbol> &ys, const List<SigT<symbol, crane::obj>> &stk) {
    if (std::holds_alternative<typename List<symbol>::Nil>(ys.v())) {
      return std::make_optional<symbols_semty>(std::monostate{});
    }
    const auto &[y, ys_] = std::get<typename List<symbol>::Cons>(ys.v());
    if (std::holds_alternative<typename List<SigT<symbol, crane::obj>>::Nil>(
            stk.v())) {
      return std::optional<symbols_semty>();
    }
    const auto &[s0, stk_] =
        std::get<typename List<SigT<symbol, crane::obj>>::Cons>(stk.v());
    const auto &[s, v] = s0;
    if (symbol_eq_dec(crane::any_cast<symbol>(s), y)) {
      auto _cs = assemble(*ys_, *stk_);
      if (_cs.has_value()) {
        const auto &rest = *_cs;
        return std::make_optional<symbols_semty>(
            std::make_pair(crane::obj(v), crane::obj(rest)));
      }
      return std::optional<symbols_semty>();
    }
    return std::optional<symbols_semty>();
  }

  static crane::obj
  action_of(const SigT<std::pair<typename Ty::nonterminal, List<symbol>>,
                       std::pair<crane::obj, crane::obj>> &e,
            symbols_semty x) {
    const auto &[x0, p] = e;
    const auto &[_, _] = x0;
    const auto &[_, a] = p;
    auto act = crane::any_cast<crane::fn<crane::obj(tuple)>>(a);
    return crane_call_erased(act, std::move(x));
  }

  static std::optional<crane::obj>
  run_entry(const SigT<std::pair<typename Ty::nonterminal, List<symbol>>,
                       std::pair<crane::obj, crane::obj>> &e,
            const List<SigT<symbol, crane::obj>> &stk) {
    auto _cs = assemble(e.projT1().second, stk);
    if (_cs.has_value()) {
      const auto &vs = *_cs;
      return std::make_optional<crane::obj>(crane::obj(action_of(e, vs)));
    }
    return std::optional<crane::obj>();
  }
};

struct Val {
  // TYPES
  struct VN {
    uint64_t a0;
  };

  struct VL {
    std::shared_ptr<List<Val>> a0;
  };

  using variant_t = std::variant<VN, VL>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Val() {}

  explicit Val(VN _v) : v_(std::move(_v)) {}

  explicit Val(VL _v) : v_(std::move(_v)) {}

  static Val vn(uint64_t a0) { return Val(VN{a0}); }

  static Val vl(List<Val> a0);
  // MANIPULATORS
  ~Val();
  Val(const Val &) = default;
  Val &operator=(const Val &) = default;
  Val(Val &&) = default;
  Val &operator=(Val &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct MySym {
  enum class Term { LBRACE, RBRACE };

  template <typename P> static P term_rect(P lBRACE, P rBRACE, Term t) {
    switch (t) {
    case Term::LBRACE: {
      return lBRACE;
    }
    case Term::RBRACE: {
      return rBRACE;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P term_rec(P lBRACE, P rBRACE, Term t) {
    return term_rect<P>(std::move(lBRACE), std::move(rBRACE), t);
  }

  enum class Nt { ELEM, LST };

  template <typename P> static P nt_rect(P eLEM, P lST, Nt n) {
    switch (n) {
    case Nt::ELEM: {
      return eLEM;
    }
    case Nt::LST: {
      return lST;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P nt_rec(P eLEM, P lST, Nt n) {
    return nt_rect<P>(std::move(eLEM), std::move(lST), n);
  }

  using terminal = Term;
  using nonterminal = Nt;
  static bool t_eq_dec(Term x, Term y);
  static bool nt_eq_dec(Nt x, Nt y);
  using t_semty = std::monostate;
  using nt_semty = crane::obj;
};

using MyDefs = DefsFn<MySym>;
const MyDefs::grammar entries =
    List<SigT<std::pair<MySym::Nt, List<MyDefs::symbol>>,
              std::pair<crane::obj, crane::obj>>>::cons(
        SigT<std::pair<MySym::Nt, List<MyDefs::symbol>>,
             std::pair<crane::obj, crane::obj>>::existt(
            std::make_pair(MySym::Nt::LST,
                           List<MyDefs::symbol>::of(
                               {MyDefs::symbol::t(MySym::Term::LBRACE),
                                MyDefs::symbol::nt(MySym::Nt::ELEM),
                                MyDefs::symbol::nt(MySym::Nt::LST),
                                MyDefs::symbol::t(MySym::Term::RBRACE)})),
            std::make_pair(
                crane::obj(crane_erase_fn([](const auto &) { return true; })),
                crane::obj(crane_erase_fn([](const auto &tup) {
                  const auto &[_, y0] =
                      crane::any_cast<std::pair<crane::obj, crane::obj>>(tup);
                  const auto &[pr, y1] =
                      crane::any_cast<std::pair<crane::obj, crane::obj>>(y0);
                  const auto &[prs, y2] =
                      crane::any_cast<std::pair<crane::obj, crane::obj>>(y1);
                  const auto &[_, _] =
                      crane::any_cast<std::pair<crane::obj, crane::obj>>(y2);
                  return List<std::pair<uint64_t, Val>>::cons(
                      crane_any_cast<std::pair<uint64_t, Val>>(pr),
                      crane::any_cast<List<crane::obj>>(prs));
                })))),
        List<SigT<std::pair<MySym::Nt, List<MyDefs::symbol>>,
                  std::pair<crane::obj, crane::obj>>>::nil());

inline Val Val::vl(List<Val> a0) {
  return Val(VL{std::make_shared<List<Val>>(std::move(a0))});
}

inline Val::~Val() {
  // Release the children this node alone owns in a loop, not recursively, so a
  // deep value cannot overflow the stack.
  if (std::holds_alternative<VN>(v_mut())) {
    return;
  }
  crane::small_vector<std::shared_ptr<Val>> _stack = {};
  auto _drain = [&](variant_t &_v) {
    if (auto *_alt = std::get_if<VL>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        auto _lp = _alt->a0.get();
        while (std::holds_alternative<List<Val>::Cons>(_lp->v())) {
          auto &_lc = std::get<List<Val>::Cons>(_lp->v_mut());
          _stack.push_back(std::make_shared<Val>(std::move(_lc.a)));
          if (_lc.l && _lc.l.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _lp = _lc.l.get();
          } else {
            break;
          }
        }
        _alt->a0.reset();
      }
    }
  };
  _drain(v_mut());
  while (!_stack.empty()) {
    auto _cur = std::move(_stack.back());
    _stack.pop_back();
    if (_cur.use_count() == 1) {
      std::atomic_thread_fence(std::memory_order_acquire);
      _drain(_cur->v_mut());
    }
  }
}
