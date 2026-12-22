#pragma once
/// @file
/// A large parameter that a mutual fixpoint only passes along is taken by
/// value, and copied at every call that is not its last use, as soon as a local
/// `fix` in the block captures it.
///
/// `walk` and `walk_forest` never consume `env`: they read `f0` and pass `env`
/// to recursive calls, a `flat_map` closure and the local `go`. Without `go`
/// (FCons t tl =\> walk w env t ++ walk_forest w env tl), both take
/// `const big &env`. With `go`, both take `big env`, so each recursive call in
/// a branch copies the whole record into its own temporary, and clang keeps one
/// stack slot per copy. Here `big` is about 4 KB and `walk`'s frame is 11488
/// bytes at -O2 (clang 22).
///
/// Found in qedb: Sql/ColumnRefs.v `expr_columns` took the 11 KB catalog by
/// value (its block has two local fixes in `query_columns_in`) and made 70
/// copies, a 815 KB frame, so a WHERE of 14 conjuncts overflowed an 8 MB stack.
/// qedb now passes two small fields instead.
///
/// Expected: `env` by const reference in both functions. Actual: by value.
/// Checked with the Crane installed in the crane-rocq93-flambda switch (qedb's
/// CRANE_COMMIT); not built here.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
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

  /// `flat_map`.
  template <typename T1, typename F>
    requires std::is_invocable_r_v<List<T1>, F &, A &>
  List<T1> flat_map(F &&f) const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_flat_map {
      A x;
    };

    using _frame = std::variant<_call, _after_flat_map>;
    List<T1> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = List<T1>::nil();
        } else {
          const auto &[x, l0] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_flat_map{x});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_flat_map>(_popped));
        _stack.pop_back();
        _result = f(x).app(std::move(_result));
      }
    }
    return _result;
  }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct big {
  List<uint64_t> f0;
  List<uint64_t> f1;
  List<uint64_t> f2;
  List<uint64_t> f3;
  List<uint64_t> f4;
  List<uint64_t> f5;
  List<uint64_t> f6;
  List<uint64_t> f7;
  List<uint64_t> f8;
  List<uint64_t> f9;
  List<uint64_t> f10;
  List<uint64_t> f11;
  List<uint64_t> f12;
  List<uint64_t> f13;
  List<uint64_t> f14;
  List<uint64_t> f15;
  List<uint64_t> f16;
  List<uint64_t> f17;
  List<uint64_t> f18;
  List<uint64_t> f19;
  List<uint64_t> f20;
  List<uint64_t> f21;
  List<uint64_t> f22;
  List<uint64_t> f23;
  List<uint64_t> f24;
  List<uint64_t> f25;
  List<uint64_t> f26;
  List<uint64_t> f27;
  List<uint64_t> f28;
  List<uint64_t> f29;
  List<uint64_t> f30;
  List<uint64_t> f31;
  List<uint64_t> f32;
  List<uint64_t> f33;
  List<uint64_t> f34;
  List<uint64_t> f35;
  List<uint64_t> f36;
  List<uint64_t> f37;
  List<uint64_t> f38;
  List<uint64_t> f39;
  List<uint64_t> f40;
  List<uint64_t> f41;
  List<uint64_t> f42;
  List<uint64_t> f43;
  List<uint64_t> f44;
  List<uint64_t> f45;
  List<uint64_t> f46;
  List<uint64_t> f47;
  List<uint64_t> f48;
  List<uint64_t> f49;
  List<uint64_t> f50;
  List<uint64_t> f51;
  List<uint64_t> f52;
  List<uint64_t> f53;
  List<uint64_t> f54;
  List<uint64_t> f55;
  List<uint64_t> f56;
  List<uint64_t> f57;
  List<uint64_t> f58;
  List<uint64_t> f59;
  List<uint64_t> f60;
  List<uint64_t> f61;
  List<uint64_t> f62;
  List<uint64_t> f63;
  List<uint64_t> f64;
  List<uint64_t> f65;
  List<uint64_t> f66;
  List<uint64_t> f67;
  List<uint64_t> f68;
  List<uint64_t> f69;
  List<uint64_t> f70;
  List<uint64_t> f71;
  List<uint64_t> f72;
  List<uint64_t> f73;
  List<uint64_t> f74;
  List<uint64_t> f75;
  List<uint64_t> f76;
  List<uint64_t> f77;
  List<uint64_t> f78;
  List<uint64_t> f79;
  List<uint64_t> f80;
  List<uint64_t> f81;
  List<uint64_t> f82;
  List<uint64_t> f83;
  List<uint64_t> f84;
  List<uint64_t> f85;
  List<uint64_t> f86;
  List<uint64_t> f87;
  List<uint64_t> f88;
  List<uint64_t> f89;
  List<uint64_t> f90;
  List<uint64_t> f91;
  List<uint64_t> f92;
  List<uint64_t> f93;
  List<uint64_t> f94;
  List<uint64_t> f95;
  List<uint64_t> f96;
  List<uint64_t> f97;
  List<uint64_t> f98;
  List<uint64_t> f99;
  List<uint64_t> f100;
  List<uint64_t> f101;
  List<uint64_t> f102;
  List<uint64_t> f103;
  List<uint64_t> f104;
  List<uint64_t> f105;
  List<uint64_t> f106;
  List<uint64_t> f107;
  List<uint64_t> f108;
  List<uint64_t> f109;
  List<uint64_t> f110;
  List<uint64_t> f111;
  List<uint64_t> f112;
  List<uint64_t> f113;
  List<uint64_t> f114;
  List<uint64_t> f115;
  List<uint64_t> f116;
  List<uint64_t> f117;
  List<uint64_t> f118;
  List<uint64_t> f119;
  List<uint64_t> f120;
  List<uint64_t> f121;
  List<uint64_t> f122;
  List<uint64_t> f123;
  List<uint64_t> f124;
  List<uint64_t> f125;
  List<uint64_t> f126;
  List<uint64_t> f127;
};

struct Forest;
struct Tree;
struct Forest;

struct Tree {
  // TYPES
  struct Leaf {};

  struct N2 {
    std::shared_ptr<Tree> a0;
    std::shared_ptr<Tree> a1;
  };

  struct N3 {
    std::shared_ptr<Tree> a0;
    std::shared_ptr<Tree> a1;
    std::shared_ptr<Tree> a2;
  };

  struct NL {
    std::shared_ptr<List<Tree>> a0;
  };

  struct NF {
    std::shared_ptr<Forest> a0;
  };

  using variant_t = std::variant<Leaf, N2, N3, NL, NF>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Tree() {}

  explicit Tree(Leaf _v) : v_(_v) {}

  explicit Tree(N2 _v) : v_(std::move(_v)) {}

  explicit Tree(N3 _v) : v_(std::move(_v)) {}

  explicit Tree(NL _v) : v_(std::move(_v)) {}

  explicit Tree(NF _v) : v_(std::move(_v)) {}

  static Tree leaf();
  static Tree n2(crane::shared_child_slot<Tree> a0,
                 crane::shared_child_slot<Tree> a1);
  static Tree n3(crane::shared_child_slot<Tree> a0,
                 crane::shared_child_slot<Tree> a1,
                 crane::shared_child_slot<Tree> a2);
  static Tree nl(List<Tree> a0);
  static Tree nf(Forest a0);
  // MANIPULATORS
  ~Tree();
  Tree(const Tree &) = default;
  Tree &operator=(const Tree &) = default;
  Tree(Tree &&) = default;
  Tree &operator=(Tree &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  List<uint64_t> walk(List<uint64_t> w, big env) const;
};

struct Forest {
  // TYPES
  struct FNil {};

  struct FCons {
    std::shared_ptr<Tree> a0;
    std::shared_ptr<Forest> a1;
  };

  using variant_t = std::variant<FNil, FCons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Forest() {}

  explicit Forest(FNil _v) : v_(_v) {}

  explicit Forest(FCons _v) : v_(std::move(_v)) {}

  static Forest fnil();
  static Forest fcons(Tree a0, crane::shared_child_slot<Forest> a1);
  static Forest of(std::initializer_list<Tree> xs);
  // MANIPULATORS
  ~Forest();
  Forest(const Forest &) = default;
  Forest &operator=(const Forest &) = default;
  Forest(Forest &&) = default;
  Forest &operator=(Forest &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  List<uint64_t> walk_forest(List<uint64_t> w, big env) const;
};

inline Tree Tree::leaf() { return Tree(Leaf{}); }

inline Tree Tree::n2(crane::shared_child_slot<Tree> a0,
                     crane::shared_child_slot<Tree> a1) {
  return Tree(N2{a0.take(), a1.take()});
}

inline Tree Tree::n3(crane::shared_child_slot<Tree> a0,
                     crane::shared_child_slot<Tree> a1,
                     crane::shared_child_slot<Tree> a2) {
  return Tree(N3{a0.take(), a1.take(), a2.take()});
}

inline Tree Tree::nl(List<Tree> a0) {
  return Tree(NL{std::make_shared<List<Tree>>(std::move(a0))});
}

inline Tree Tree::nf(Forest a0) {
  return Tree(NF{std::make_shared<Forest>(std::move(a0))});
}

inline Tree::~Tree() {
  // Release the children this node alone owns in a loop, not recursively, so a
  // deep value cannot overflow the stack.
  crane::small_vector<crane::obj> _stack = {};
  auto _drain_self = [&](variant_t &_v) {
    if (auto *_alt = std::get_if<N2>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        _stack.push_back(std::move(_alt->a0));
      }
      if (_alt->a1 && _alt->a1.use_count() == 1) {
        _stack.push_back(std::move(_alt->a1));
      }
    }
    if (auto *_alt = std::get_if<N3>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        _stack.push_back(std::move(_alt->a0));
      }
      if (_alt->a1 && _alt->a1.use_count() == 1) {
        _stack.push_back(std::move(_alt->a1));
      }
      if (_alt->a2 && _alt->a2.use_count() == 1) {
        _stack.push_back(std::move(_alt->a2));
      }
    }
    if (auto *_alt = std::get_if<NL>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        auto _lp = _alt->a0.get();
        while (std::holds_alternative<List<Tree>::Cons>(_lp->v())) {
          auto &_lc = std::get<List<Tree>::Cons>(_lp->v_mut());
          _stack.push_back(std::make_shared<Tree>(std::move(_lc.a)));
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
    if (auto *_alt = std::get_if<NF>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        _stack.push_back(std::move(_alt->a0));
      }
    }
  };
  _drain_self(v_mut());
  while (!_stack.empty()) {
    auto _cur = std::move(_stack.back());
    _stack.pop_back();
    if (auto *_sp = crane::any_cast<std::shared_ptr<Tree>>(&_cur)) {
      if (*_sp && _sp->use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        _drain_self((*_sp)->v_mut());
      }
    } else {
      if (auto *_sp = crane::any_cast<std::shared_ptr<Forest>>(&_cur)) {
        if (*_sp && _sp->use_count() == 1) {
          auto &_pv = (*_sp)->v_mut();
          if (auto *_alt = std::get_if<Forest::FCons>(&_pv)) {
            if (_alt->a0 && _alt->a0.use_count() == 1) {
              _stack.push_back(std::move(_alt->a0));
            }
            if (_alt->a1 && _alt->a1.use_count() == 1) {
              _stack.push_back(std::move(_alt->a1));
            }
          }
        }
      }
    }
  }
}

inline List<uint64_t> Tree::walk(List<uint64_t> w, big env) const {
  const Tree *_self = this;

  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const Tree *_self;
  };

  struct _after_first_walk {
    const Tree *b;
  };

  struct _after_second_walk {
    List<uint64_t> walk_result;
  };

  struct _after_first_walk_in_N3 {
    const Tree *b;
    const Tree *c;
  };

  struct _after_second_walk_in_N3 {
    const Tree *c;
    List<uint64_t> walk_result;
  };

  struct _after_third_walk {
    List<uint64_t> walk_result_0;
    List<uint64_t> walk_result_1;
  };

  using _frame = std::variant<_call, _after_first_walk, _after_second_walk,
                              _after_first_walk_in_N3, _after_second_walk_in_N3,
                              _after_third_walk>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{_self});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [_self] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<Tree::Leaf>(_self->v())) {
        _result = env.f0;
      } else if (std::holds_alternative<Tree::N2>(_self->v())) {
        const auto &[a, b] = std::get<Tree::N2>(_self->v());
        _stack.emplace_back(_after_first_walk{b.get()});
        _stack.emplace_back(_call{a.get()});
      } else if (std::holds_alternative<Tree::N3>(_self->v())) {
        const auto &[a, b, c] = std::get<Tree::N3>(_self->v());
        _stack.emplace_back(_after_first_walk_in_N3{b.get(), c.get()});
        _stack.emplace_back(_call{a.get()});
      } else if (std::holds_alternative<Tree::NL>(_self->v())) {
        const auto &[ts] = std::get<Tree::NL>(_self->v());
        _result = ts->template flat_map<uint64_t>(
            [=](Tree _x0) -> List<uint64_t> { return _x0.walk(w, env); });
      } else {
        const auto &[f] = std::get<Tree::NF>(_self->v());
        if (std::holds_alternative<Forest::FNil>(f->v())) {
          _result = w;
        } else {
          const auto &[t, tl] = std::get<Forest::FCons>(f->v());
          List<uint64_t> go;
          auto go0 =
              [&](List<uint64_t> acc, const List<Tree> &ts) -> List<uint64_t> {
                const List<Tree> *cur_ts = &ts;
                List<uint64_t> cur_acc = std::move(acc);
                while (const auto *c =
                           std::get_if<List<Tree>::Cons>(&cur_ts->v())) {
                  const auto &[u, us] = *c;
                  List<uint64_t> _tmp1 = u.walk(std::move(cur_acc), env);
                  cur_ts = us.get();
                  cur_acc = std::move(_tmp1);
                }
                return cur_acc;
              };
          go = go0(w, List<Tree>::cons(*t, List<Tree>::nil()));
          _result = go.app(tl->walk_forest(w, env));
        }
      }
    } else if (std::holds_alternative<_after_first_walk>(_popped)) {
      auto [b_ptr] = std::move(std::get<_after_first_walk>(_popped));
      _stack.pop_back();
      const Tree &b = *b_ptr;
      _stack.emplace_back(_after_second_walk{std::move(_result)});
      _stack.emplace_back(_call{b_ptr});
    } else if (std::holds_alternative<_after_second_walk>(_popped)) {
      auto [ca] = std::move(std::get<_after_second_walk>(_popped));
      _stack.pop_back();
      List<uint64_t> cb = std::move(_result);
      _result = ca.app(std::move(cb));
    } else if (std::holds_alternative<_after_first_walk_in_N3>(_popped)) {
      const Tree &c = *std::get<_after_first_walk_in_N3>(_popped).c;
      auto [b_ptr, _] = std::move(std::get<_after_first_walk_in_N3>(_popped));
      _stack.pop_back();
      const Tree &b = *b_ptr;
      _stack.emplace_back(_after_second_walk_in_N3{&c, std::move(_result)});
      _stack.emplace_back(_call{b_ptr});
    } else if (std::holds_alternative<_after_second_walk_in_N3>(_popped)) {
      auto [c_ptr, ca] = std::move(std::get<_after_second_walk_in_N3>(_popped));
      _stack.pop_back();
      const Tree &c = *c_ptr;
      _stack.emplace_back(_after_third_walk{std::move(ca), std::move(_result)});
      _stack.emplace_back(_call{c_ptr});
    } else {
      auto [ca, cb] = std::move(std::get<_after_third_walk>(_popped));
      _stack.pop_back();
      List<uint64_t> cc = std::move(_result);
      _result = ca.app(cb.app(std::move(cc)));
    }
  }
  return _result;
}

inline Forest Forest::fnil() { return Forest(FNil{}); }

inline Forest Forest::fcons(Tree a0, crane::shared_child_slot<Forest> a1) {
  return Forest(FCons{std::make_shared<Tree>(std::move(a0)), a1.take()});
}

inline Forest Forest::of(std::initializer_list<Tree> xs) {
  Forest l = Forest::fnil();
  for (auto &x : std::views::reverse(xs)) {
    l = Forest::fcons(x, std::move(l));
  }
  return l;
}

inline Forest::~Forest() {
  // Release the children this node alone owns in a loop, not recursively, so a
  // deep value cannot overflow the stack.
  crane::small_vector<crane::obj> _stack = {};
  auto _drain_self = [&](variant_t &_v) {
    if (auto *_alt = std::get_if<FCons>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        _stack.push_back(std::move(_alt->a0));
      }
      if (_alt->a1 && _alt->a1.use_count() == 1) {
        _stack.push_back(std::move(_alt->a1));
      }
    }
  };
  _drain_self(v_mut());
  while (!_stack.empty()) {
    auto _cur = std::move(_stack.back());
    _stack.pop_back();
    if (auto *_sp = crane::any_cast<std::shared_ptr<Forest>>(&_cur)) {
      if (*_sp && _sp->use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        _drain_self((*_sp)->v_mut());
      }
    } else {
      if (auto *_sp = crane::any_cast<std::shared_ptr<Tree>>(&_cur)) {
        if (*_sp && _sp->use_count() == 1) {
          auto &_pv = (*_sp)->v_mut();
          if (auto *_alt = std::get_if<Tree::N2>(&_pv)) {
            if (_alt->a0 && _alt->a0.use_count() == 1) {
              _stack.push_back(std::move(_alt->a0));
            }
            if (_alt->a1 && _alt->a1.use_count() == 1) {
              _stack.push_back(std::move(_alt->a1));
            }
          }
          if (auto *_alt = std::get_if<Tree::N3>(&_pv)) {
            if (_alt->a0 && _alt->a0.use_count() == 1) {
              _stack.push_back(std::move(_alt->a0));
            }
            if (_alt->a1 && _alt->a1.use_count() == 1) {
              _stack.push_back(std::move(_alt->a1));
            }
            if (_alt->a2 && _alt->a2.use_count() == 1) {
              _stack.push_back(std::move(_alt->a2));
            }
          }
          if (auto *_alt = std::get_if<Tree::NF>(&_pv)) {
            if (_alt->a0 && _alt->a0.use_count() == 1) {
              _stack.push_back(std::move(_alt->a0));
            }
          }
        }
      }
    }
  }
}

inline List<uint64_t> Forest::walk_forest(List<uint64_t> w, big env) const {
  const Forest *_self = this;

  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const Forest *_self;
  };

  struct _after_walk_forest {
    List<uint64_t> go;
  };

  using _frame = std::variant<_call, _after_walk_forest>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{_self});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [_self] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<Forest::FNil>(_self->v())) {
        _result = w;
      } else {
        const auto &[t, tl] = std::get<Forest::FCons>(_self->v());
        List<uint64_t> go;
        auto go0 =
            [&](List<uint64_t> acc, const List<Tree> &ts) -> List<uint64_t> {
              const List<Tree> *cur_ts = &ts;
              List<uint64_t> cur_acc = std::move(acc);
              while (const auto *c =
                         std::get_if<List<Tree>::Cons>(&cur_ts->v())) {
                const auto &[u, us] = *c;
                List<uint64_t> _tmp1 = u.walk(std::move(cur_acc), env);
                cur_ts = us.get();
                cur_acc = std::move(_tmp1);
              }
              return cur_acc;
            };
        go = go0(w, List<Tree>::cons(*t, List<Tree>::nil()));
        _stack.emplace_back(_after_walk_forest{std::move(go)});
        _stack.emplace_back(_call{tl.get()});
      }
    } else {
      auto [go] = std::move(std::get<_after_walk_forest>(_popped));
      _stack.pop_back();
      _result = go.app(std::move(_result));
    }
  }
  return _result;
}

[[gnu::used]] inline const big mk = big{
    List<uint64_t>::cons(1, List<uint64_t>::nil()), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil(),
    List<uint64_t>::nil(), List<uint64_t>::nil(), List<uint64_t>::nil()};
Tree chain(uint64_t n);
uint64_t count(uint64_t n);
