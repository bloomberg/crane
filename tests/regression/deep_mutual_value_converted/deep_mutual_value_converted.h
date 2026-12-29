#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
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
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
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
};

template <typename M>
concept Symbols = requires {
  typename M::terminal;
  typename M::value;
};

struct DeepMutualValueConverted {
  template <typename A> struct tree;
  template <typename A> struct forest;
  template <typename A> struct mark;

  template <typename A> struct tree {
    // TYPES
    struct Node {
      A x;
      std::shared_ptr<mark<A>> m;
      std::shared_ptr<forest<A>> f;
    };

    using variant_t = std::variant<Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    template <typename U>
    explicit tree(crane::source_node<tree<U>> _node)
        : v_([&](const tree<U> &_other) -> variant_t {
            const auto &[x, m, f] =
                std::get<typename tree<U>::Node>(_other.v());
            return Node{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(x);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                nullptr,
                nullptr};
          }(_node.value)) {}

    template <typename U>
    tree(const tree<U> &_other) : tree(crane::node_of(_other)) {
      crane::convert_block_children(
          *this,
          _other,
          [&](tree<A> &_to, const tree<U> &_from, auto &_pending) {
            if (auto *_src = std::get_if<typename tree<U>::Node>(&_from.v())) {
              if (_src->m) {
                std::get<Node>(_to.v_mut())
                    .m = std::make_shared<mark<A>>(crane::node_of(*_src->m));
                _pending.add(std::get<Node>(_to.v_mut()).m, _src->m);
              }
              if (_src->f) {
                std::get<Node>(_to.v_mut())
                    .f = std::make_shared<forest<A>>(crane::node_of(*_src->f));
                _pending.add(std::get<Node>(_to.v_mut()).f, _src->f);
              }
            }
          },
          [&](forest<A> &_to, const forest<U> &_from, auto &_pending) {
            if (auto *_src =
                    std::get_if<typename forest<U>::FCons>(&_from.v())) {
              if (_src->t) {
                std::get<typename forest<A>::FCons>(_to.v_mut())
                    .t = std::make_shared<tree<A>>(crane::node_of(*_src->t));
                _pending.add(std::get<typename forest<A>::FCons>(_to.v_mut()).t,
                             _src->t);
              }
              if (_src->f) {
                std::get<typename forest<A>::FCons>(_to.v_mut())
                    .f = std::make_shared<forest<A>>(crane::node_of(*_src->f));
                _pending.add(std::get<typename forest<A>::FCons>(_to.v_mut()).f,
                             _src->f);
              }
            }
          });
    }

    static tree<A> node(A x, mark<A> m, forest<A> f) {
      return tree<A>(Node{std::move(x), std::make_shared<mark<A>>(std::move(m)),
                          std::make_shared<forest<A>>(std::move(f))});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<
          std::variant<std::shared_ptr<tree<A>>, std::shared_ptr<forest<A>>,
                       std::shared_ptr<mark<A>>>> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->m && _alt->m.use_count() == 1) {
            _stack.push_back(std::move(_alt->m));
          }
          if (_alt->f && _alt->f.use_count() == 1) {
            _stack.push_back(std::move(_alt->f));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = std::get_if<std::shared_ptr<tree<A>>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = std::get_if<std::shared_ptr<forest<A>>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<typename forest<A>::FCons>(&_pv)) {
                if (_alt->t && _alt->t.use_count() == 1) {
                  _stack.push_back(std::move(_alt->t));
                }
                if (_alt->f && _alt->f.use_count() == 1) {
                  _stack.push_back(std::move(_alt->f));
                }
              }
            }
          } else {
            if (auto *_sp = std::get_if<std::shared_ptr<mark<A>>>(&_cur)) {
              if (*_sp && _sp->use_count() == 1) {
                auto &_pv = (*_sp)->v_mut();
              }
            }
          }
        }
      }
    }

    tree(const tree &) = default;
    tree &operator=(const tree &) = default;
    tree(tree &&) = default;
    tree &operator=(tree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A> struct forest {
    // TYPES
    struct FNil {};

    struct FCons {
      std::shared_ptr<tree<A>> t;
      std::shared_ptr<forest<A>> f;
    };

    using variant_t = std::variant<FNil, FCons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    forest() {}

    explicit forest(FNil _v) : v_(_v) {}

    explicit forest(FCons _v) : v_(std::move(_v)) {}

    template <typename U>
    explicit forest(crane::source_node<forest<U>> _node)
        : v_([](const forest<U> &_other) -> variant_t {
            if (std::holds_alternative<typename forest<U>::FNil>(_other.v())) {
              return FNil{};
            } else {
              return FCons{nullptr, nullptr};
            }
          }(_node.value)) {}

    template <typename U>
    forest(const forest<U> &_other) : forest(crane::node_of(_other)) {
      crane::convert_block_children(
          *this,
          _other,
          [&](forest<A> &_to, const forest<U> &_from, auto &_pending) {
            if (auto *_src =
                    std::get_if<typename forest<U>::FCons>(&_from.v())) {
              if (_src->t) {
                std::get<FCons>(_to.v_mut())
                    .t = std::make_shared<tree<A>>(crane::node_of(*_src->t));
                _pending.add(std::get<FCons>(_to.v_mut()).t, _src->t);
              }
              if (_src->f) {
                std::get<FCons>(_to.v_mut())
                    .f = std::make_shared<forest<A>>(crane::node_of(*_src->f));
                _pending.add(std::get<FCons>(_to.v_mut()).f, _src->f);
              }
            }
          },
          [&](tree<A> &_to, const tree<U> &_from, auto &_pending) {
            if (auto *_src = std::get_if<typename tree<U>::Node>(&_from.v())) {
              if (_src->m) {
                std::get<typename tree<A>::Node>(_to.v_mut())
                    .m = std::make_shared<mark<A>>(crane::node_of(*_src->m));
                _pending.add(std::get<typename tree<A>::Node>(_to.v_mut()).m,
                             _src->m);
              }
              if (_src->f) {
                std::get<typename tree<A>::Node>(_to.v_mut())
                    .f = std::make_shared<forest<A>>(crane::node_of(*_src->f));
                _pending.add(std::get<typename tree<A>::Node>(_to.v_mut()).f,
                             _src->f);
              }
            }
          });
    }

    static forest<A> fnil() { return forest<A>(FNil{}); }

    static forest<A> fcons(tree<A> t, crane::shared_child_slot<forest<A>> f) {
      return forest<A>(FCons{std::make_shared<tree<A>>(std::move(t)),
                             f.take()});
    }

    // MANIPULATORS
    ~forest() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<
          std::variant<std::shared_ptr<forest<A>>, std::shared_ptr<tree<A>>,
                       std::shared_ptr<mark<A>>>> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<FCons>(&_v)) {
          if (_alt->t && _alt->t.use_count() == 1) {
            _stack.push_back(std::move(_alt->t));
          }
          if (_alt->f && _alt->f.use_count() == 1) {
            _stack.push_back(std::move(_alt->f));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = std::get_if<std::shared_ptr<forest<A>>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = std::get_if<std::shared_ptr<tree<A>>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<typename tree<A>::Node>(&_pv)) {
                if (_alt->m && _alt->m.use_count() == 1) {
                  _stack.push_back(std::move(_alt->m));
                }
                if (_alt->f && _alt->f.use_count() == 1) {
                  _stack.push_back(std::move(_alt->f));
                }
              }
            }
          } else {
            if (auto *_sp = std::get_if<std::shared_ptr<mark<A>>>(&_cur)) {
              if (*_sp && _sp->use_count() == 1) {
                auto &_pv = (*_sp)->v_mut();
              }
            }
          }
        }
      }
    }

    forest(const forest &) = default;
    forest &operator=(const forest &) = default;
    forest(forest &&) = default;
    forest &operator=(forest &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A> struct mark {
    // TYPES
    struct NoMark {};

    struct Mark0 {
      A x;
      List<A> t;
    };

    using variant_t = std::variant<NoMark, Mark0>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mark() {}

    explicit mark(NoMark _v) : v_(_v) {}

    explicit mark(Mark0 _v) : v_(std::move(_v)) {}

    template <typename U>
    explicit mark(crane::source_node<mark<U>> _node)
        : v_([&](const mark<U> &_other) -> variant_t {
            if (std::holds_alternative<typename mark<U>::NoMark>(_other.v())) {
              return NoMark{};
            } else {
              const auto &[x, t] =
                  std::get<typename mark<U>::Mark0>(_other.v());
              return Mark0{
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const U &>) {
                      return crane_convert<A>(x);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  crane_convert<List<A>>(t)};
            }
          }(_node.value)) {}

    template <typename U>
    mark(const mark<U> &_other) : mark(crane::node_of(_other)) {}

    static mark<A> nomark() { return mark<A>(NoMark{}); }

    static mark<A> mark0(A x, List<A> t) {
      return mark<A>(Mark0{std::move(x), std::move(t)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F>
  static P tree_rect(F &&node, const tree<A> &t) {
    const auto &[x, m, f] = std::get<typename tree<A>::Node>(t.v());
    return node(x, *m, *f);
  }

  template <typename A, typename P, typename F>
  static P tree_rec(F &&node, const tree<A> &t) {
    return tree_rect<A, P>(node, t);
  }

  template <typename A, typename P, typename F>
  static P forest_rect(P fNil, F &&fCons, const forest<A> &f) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const forest<A> *f;
    };

    struct _after_forest_rect {
      std::shared_ptr<tree<A>> t;
      std::shared_ptr<forest<A>> f0;
    };

    using _frame = std::variant<_call, _after_forest_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&f});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const forest<A> &f = *std::get<_call>(_popped).f;
        _stack.pop_back();
        if (std::holds_alternative<typename forest<A>::FNil>(f.v())) {
          _result = fNil;
        } else {
          const auto &[t, f0] = std::get<typename forest<A>::FCons>(f.v());
          _stack.emplace_back(_after_forest_rect{t, f0});
          _stack.emplace_back(_call{f0.get()});
        }
      } else {
        auto [t, f0] = std::move(std::get<_after_forest_rect>(_popped));
        _stack.pop_back();
        _result = fCons(*t, *f0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename P, typename F>
  static P forest_rec(P fNil, F &&fCons, const forest<A> &f) {
    return forest_rect<A, P>(std::move(fNil), fCons, f);
  }

  template <typename A, typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const A &, const List<A> &>
  static P mark_rect(P noMark, F &&mark0, const mark<A> &m) {
    if (std::holds_alternative<typename mark<A>::NoMark>(m.v())) {
      return noMark;
    }
    const auto &[x, t] = std::get<typename mark<A>::Mark0>(m.v());
    return mark0(x, t);
  }

  template <typename A, typename P, typename F>
  static P mark_rec(P noMark, F &&mark0, const mark<A> &m) {
    return mark_rect<A, P>(std::move(noMark), mark0, m);
  }

  template <Symbols S> struct TokenDefs {
    using token = SigT<typename S::terminal, crane::obj>;

    static uint64_t depth(uint64_t fuel,
                          const tree<SigT<typename S::terminal, crane::obj>> &t,
                          uint64_t n) {
      const tree<SigT<typename S::terminal, crane::obj>> *cur_t = &t;
      while (fuel != 0) {
        const auto &[_, m, f] = std::get<
            typename tree<SigT<typename S::terminal, crane::obj>>::Node>(
            cur_t->v());
        uint64_t n0;
        if (std::holds_alternative<
                typename mark<SigT<typename S::terminal, crane::obj>>::NoMark>(
                m->v())) {
          n0 = n + 1;
        } else {
          const auto &[_, l] = std::get<
              typename mark<SigT<typename S::terminal, crane::obj>>::Mark0>(
              m->v());
          n0 = n + 1 + 1 + l.length();
        }
        if (std::holds_alternative<
                typename forest<SigT<typename S::terminal, crane::obj>>::FNil>(
                f->v())) {
          return n0;
        }
        const auto &[t_, _] = std::get<
            typename forest<SigT<typename S::terminal, crane::obj>>::FCons>(
            f->v());
        n = n0;
        cur_t = t_.get();
        --fuel;
      }
      return n;
    }

    static uint64_t
    width(const forest<SigT<typename S::terminal, crane::obj>> &f, uint64_t n) {
      const forest<SigT<typename S::terminal, crane::obj>> *cur_f = &f;
      while (
          const auto *f = std::get_if<
              typename forest<SigT<typename S::terminal, crane::obj>>::FCons>(
              &cur_f->v())) {
        const auto &[_, f_] = *f;
        ++n;
        cur_f = f_.get();
      }
      return n;
    }
  };

  struct Concrete {
    using terminal = bool;

    struct payload {
      // DATA
      uint64_t a0;

      // ACCESSORS
      payload clone() const { return {a0}; }

      // CREATORS
      static payload payload0(uint64_t a0) { return {a0}; }
    };

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    static P payload_rect(bool, F &&payload0, const payload &p) {
      const auto &[n] = p;
      return payload0(n);
    }

    template <typename P, typename F>
    static P payload_rec(bool _x, F &&payload0, const payload &p) {
      return payload_rect<P>(_x, payload0, p);
    }

    using value = payload;
  };

  using D = TokenDefs<Concrete>;
  [[gnu::used]] static inline const D::token token0 =
      SigT<Concrete::terminal, Concrete::value>::existt(
          true, Concrete::payload::payload0(1));
  static tree<D::token> deep(uint64_t n,
                             tree<SigT<bool, Concrete::payload>> acc);
  static forest<D::token> wide(uint64_t n,
                               forest<SigT<bool, Concrete::payload>> acc);
  static uint64_t depth(uint64_t fuel,
                        const tree<SigT<bool, Concrete::payload>> &t);
  static uint64_t width(const forest<SigT<bool, Concrete::payload>> &f);
  [[gnu::used]] static inline const tree<D::token> marked =
      tree<D::token>::node(
          token0, mark<D::token>::mark0(
                      token0, List<D::token>::cons(
                                  token0, List<D::token>::cons(
                                              token0, List<D::token>::nil()))),
          forest<D::token>::fnil());
  static uint64_t deep_run(uint64_t n);
  static uint64_t wide_run(uint64_t n);
};
