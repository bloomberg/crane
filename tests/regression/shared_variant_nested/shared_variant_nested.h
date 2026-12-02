#pragma once
/// @file
/// `Set Crane SharedVariant` on inductives that hold themselves other than as a
/// direct field: a rose tree's children in a list, an optional child, and
/// mutual inductives holding each other; and on a large one that does not hold
/// itself at all.

#include "crane_variant.h"
#include "shared_variant.h"
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>

/// Polymorphic lists and some operations
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    crane::shared_box<List<A>> l;
  };

  using variant_t = crane::shared_variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, List<A> l) {
    return List<A>(
        Cons{std::move(a), crane::shared_box<List<A>>::make(std::move(l))});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (crane::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = crane::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const A &>
  List<T1> map(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    crane::shared_box<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (crane::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<T1>::nil();
        (_write ? *(*_write =
                        crane::shared_box<List<T1>>::make(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l0] = crane::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<T1>::Cons(f(a), nullptr);
        List<T1> &_node =
            _write ? *(*_write =
                           crane::shared_box<List<T1>>::make(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &crane::get<typename List<T1>::Cons>(_node.v_mut()).l;
        cur = l0.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct SharedVariantNested {
  struct rose {
    // TYPES
    struct RNode {
      uint64_t a0;
      crane::shared_box<List<rose>> a1;
    };

    using variant_t = crane::shared_variant<RNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    rose() {}

    explicit rose(RNode _v) : v_(std::move(_v)) {}

    static rose rnode(uint64_t a0, List<rose> a1) {
      return rose(RNode{a0,
                        crane::shared_box<List<rose>>::make(std::move(a1))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    rose rbump() const {
      const auto &[n, ts] = crane::get<rose::RNode>(this->v());
      return rose::rnode(n + 1, ts->template map<rose>(
                                    [](const rose &_x) { return _x.rbump(); }));
    }

    uint64_t rsum() const {
      const auto &[n, ts] = crane::get<rose::RNode>(this->v());
      const List<rose> &ts_value = *ts;
      return n +
             ts_value.template fold_left<uint64_t>(
                 [](uint64_t acc, const rose &t0) { return acc + t0.rsum(); },
                 UINT64_C(0));
    }

    template <typename P, typename F0> P rose_rec(F0 &&f) const {
      return this->template rose_rect<P>(f);
    }

    template <typename P, typename F0> P rose_rect(F0 &&f) const {
      const auto &[n, l] = crane::get<rose::RNode>(this->v());
      return f(n, *l);
    }
  };

  static inline const rose r0 = crane::immortal(rose::rnode(
      UINT64_C(1),
      List<rose>::cons(
          rose::rnode(UINT64_C(2), List<rose>::nil()),
          List<rose>::cons(
              rose::rnode(
                  UINT64_C(3),
                  List<rose>::cons(rose::rnode(UINT64_C(4), List<rose>::nil()),
                                   List<rose>::nil())),
              List<rose>::nil()))));
  static inline const rose r1 = crane::immortal(r0.rbump());

  struct chain {
    // TYPES
    struct Link {
      uint64_t a0;
      std::shared_ptr<std::optional<chain>> a1;
    };

    using variant_t = crane::shared_variant<Link>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    chain() {}

    explicit chain(Link _v) : v_(std::move(_v)) {}

    static chain link(uint64_t a0, std::optional<chain> a1) {
      return chain(
          Link{a0, std::make_shared<std::optional<chain>>(std::move(a1))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t clen() const {
      // Loop replaces the recursion; _pending counts the calls still to finish.
      std::size_t _pending = 0;
      const chain *cur = this;
      while (true) {
        auto &&_sv = *cur;
        const auto &[_, o] = crane::get<chain::Link>(_sv.v());
        if ((*o).has_value()) {
          const chain &c_ = **o;
          ++_pending;
          cur = &c_;
        } else {
          uint64_t _result = 1;
          while (_pending != 0) {
            ++_result;
            --_pending;
          }
          return _result;
        }
      }
    }

    template <typename P, typename F0> P chain_rec(F0 &&f) const {
      return this->template chain_rect<P>(f);
    }

    template <typename P, typename F0> P chain_rect(F0 &&f) const {
      const auto &[n, o] = crane::get<chain::Link>(this->v());
      return f(n, *o);
    }
  };

  static inline const chain c0 = crane::immortal(chain::link(
      UINT64_C(1), std::make_optional<chain>(chain::link(
                       UINT64_C(2), std::make_optional<chain>(chain::link(
                                        UINT64_C(3),
                                        std::optional<chain>()))))));
  struct stmt;
  struct expr;

  struct stmt {
    // TYPES
    struct Assign {
      uint64_t a0;
      crane::shared_box<expr> a1;
    };

    struct Seq {
      crane::shared_box<stmt> a0;
      crane::shared_box<stmt> a1;
    };

    struct Skip {};

    using variant_t = crane::shared_variant<Assign, Seq, Skip>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    stmt() {}

    explicit stmt(Assign _v) : v_(std::move(_v)) {}

    explicit stmt(Seq _v) : v_(std::move(_v)) {}

    explicit stmt(Skip _v) : v_(_v) {}

    static stmt assign(uint64_t a0, expr a1) {
      return stmt(Assign{a0, crane::shared_box<expr>::make(std::move(a1))});
    }

    static stmt seq(stmt a0, stmt a1) {
      return stmt(Seq{crane::shared_box<stmt>::make(std::move(a0)),
                      crane::shared_box<stmt>::make(std::move(a1))});
    }

    static stmt skip() { return stmt(Skip{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct expr {
    // TYPES
    struct Num {
      uint64_t a0;
    };

    struct Add {
      crane::shared_box<expr> a0;
      crane::shared_box<expr> a1;
    };

    struct Block {
      crane::shared_box<stmt> a0;
      crane::shared_box<expr> a1;
    };

    using variant_t = crane::shared_variant<Num, Add, Block>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    expr() {}

    explicit expr(Num _v) : v_(std::move(_v)) {}

    explicit expr(Add _v) : v_(std::move(_v)) {}

    explicit expr(Block _v) : v_(std::move(_v)) {}

    static expr num(uint64_t a0) { return expr(Num{a0}); }

    static expr add(expr a0, expr a1) {
      return expr(Add{crane::shared_box<expr>::make(std::move(a0)),
                      crane::shared_box<expr>::make(std::move(a1))});
    }

    static expr block(stmt a0, expr a1) {
      return expr(Block{crane::shared_box<stmt>::make(std::move(a0)),
                        crane::shared_box<expr>::make(std::move(a1))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F0, typename F1>
  static P stmt_rect(F0 &&f, F1 &&f0, P f1, const stmt &s) {
    if (crane::holds_alternative<stmt::Assign>(s.v())) {
      const auto &[n, e] = crane::get<stmt::Assign>(s.v());
      return f(n, *e);
    } else if (crane::holds_alternative<stmt::Seq>(s.v())) {
      const auto &[s1, s2] = crane::get<stmt::Seq>(s.v());
      return f0(*s1, stmt_rect<P>(f, f0, f1, *s1), *s2,
                stmt_rect<P>(f, f0, f1, *s2));
    } else {
      return f1;
    }
  }

  template <typename P, typename F0, typename F1>
  static P stmt_rec(F0 &&f, F1 &&f0, P f1, const stmt &s) {
    return stmt_rect<P>(f, f0, std::move(f1), s);
  }

  template <typename P, typename F0, typename F1, typename F2>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
  static P expr_rect(F0 &&f, F1 &&f0, F2 &&f1, const expr &e) {
    if (crane::holds_alternative<expr::Num>(e.v())) {
      const auto &[n] = crane::get<expr::Num>(e.v());
      return f(n);
    } else if (crane::holds_alternative<expr::Add>(e.v())) {
      const auto &[e0, e1] = crane::get<expr::Add>(e.v());
      return f0(*e0, expr_rect<P>(f, f0, f1, *e0), *e1,
                expr_rect<P>(f, f0, f1, *e1));
    } else {
      const auto &[s, e0] = crane::get<expr::Block>(e.v());
      return f1(*s, *e0, expr_rect<P>(f, f0, f1, *e0));
    }
  }

  template <typename P, typename F0, typename F1, typename F2>
  static P expr_rec(F0 &&f, F1 &&f0, F2 &&f1, const expr &e) {
    return expr_rect<P>(f, f0, f1, e);
  }

  static uint64_t ssize(const stmt &s);
  static uint64_t esize(const expr &e);
  static inline const stmt s0 = crane::immortal(stmt::seq(
      stmt::assign(UINT64_C(1),
                   expr::add(expr::num(UINT64_C(2)),
                             expr::block(stmt::skip(),
                                         expr::num(UINT64_C(3))))),
      stmt::skip()));

  /// Not recursive, but large: a value is one word all the same.
  struct shape {
    // TYPES
    struct Point {};

    struct Box3 {
      uint64_t a0;
      uint64_t a1;
      uint64_t a2;
    };

    using variant_t = crane::shared_variant<Point, Box3>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    shape() {}

    explicit shape(Point _v) : v_(_v) {}

    explicit shape(Box3 _v) : v_(std::move(_v)) {}

    static shape point() { return shape(Point{}); }

    static shape box3(uint64_t a0, uint64_t a1, uint64_t a2) {
      return shape(Box3{a0, a1, a2});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t volume() const {
      if (crane::holds_alternative<shape::Point>(this->v())) {
        return 0;
      } else {
        const auto &[a, b, c] = crane::get<shape::Box3>(this->v());
        return a * b * c;
      }
    }

    template <typename P, typename F1> P shape_rec(P f, F1 &&f0) const {
      return this->template shape_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1>
      requires std::is_invocable_r_v<P, F1 &, const uint64_t &,
                                     const uint64_t &, const uint64_t &>
    P shape_rect(P f, F1 &&f0) const {
      if (crane::holds_alternative<shape::Point>(this->v())) {
        return f;
      } else {
        const auto &[n, n0, n1] = crane::get<shape::Box3>(this->v());
        return f0(n, n0, n1);
      }
    }
  };

  static inline const List<shape> shapes = crane::immortal(List<shape>::cons(
      shape::box3(UINT64_C(2), UINT64_C(3), UINT64_C(4)),
      List<shape>::cons(
          shape::point(),
          List<shape>::cons(shape::box3(UINT64_C(1), UINT64_C(1), UINT64_C(1)),
                            List<shape>::nil()))));
  static inline const uint64_t result =
      r0.rsum() + r1.rsum() + c0.clen() + ssize(s0) +
      shapes.template fold_left<uint64_t>(
          [](uint64_t n, const shape &s) { return n + s.volume(); },
          UINT64_C(0));
};
