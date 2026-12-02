#pragma once
/// @file

#include "fn.h"
#include "small_vector.h"
#include <atomic>
#include <bsl_concepts.h>
#include <bsl_functional.h>
#include <bsl_iostream.h>
#include <bsl_memory.h>
#include <bsl_optional.h>
#include <bsl_stdexcept.h>
#include <bsl_string.h>
#include <bsl_string_view.h>
#include <bsl_type_traits.h>
#include <bsl_utility.h>
#include <bsl_variant.h>
#include <bsl_vector.h>
#include <utility>

using namespace BloombergLP;
template <class From, class To>
concept convertible_to = bsl::is_convertible<From, To>::value;

template <class T, class U>
concept same_as = bsl::is_same<T, U>::value && bsl::is_same<U, T>::value;

template <typename t_A> struct List;

struct ListDef {
  /// seq computes the sequence of @p len contiguous integers that starts at
  /// @p start. For instance, `seq 2 3` is `2::3::4::nil`.
  static List<unsigned int> seq(unsigned int start, unsigned int len);
};

/// Polymorphic lists and some operations
template <typename t_A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    t_A d_a;
    bsl::shared_ptr<List<t_A>> d_l;
  };

  using variant_t = bsl::variant<Nil, Cons>;

private:
  // DATA
  variant_t d_v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : d_v_(_v) {}

  explicit List(Cons _v) : d_v_(bsl::move(_v)) {}

  static List<t_A> nil() { return List<t_A>(Nil{}); }

  static List<t_A> cons(t_A a, List<t_A> l) {
    return List<t_A>(
        Cons{bsl::move(a), bsl::make_shared<List<t_A>>(bsl::move(l))});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> bsl::shared_ptr<List<t_A>> {
      if (auto *_alt = bsl::get_if<Cons>(&_v)) {
        if (_alt->d_l && _alt->d_l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return bsl::move(_alt->d_l);
        }
      }
      return nullptr;
    };
    bsl::shared_ptr<List<t_A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return d_v_; }

  // ACCESSORS
  const variant_t &v() const { return d_v_; }

  /// combine is the opposite of split. Lists given to combine are meant to be
  /// of same length. If not, combine stops on the shorter list
  template <typename A>
  List<bsl::pair<t_A, A>> combine(const List<A> &l_) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    bsl::optional<List<bsl::pair<t_A, A>>> _root{};
    bsl::shared_ptr<List<bsl::pair<t_A, A>>> *_write = nullptr;
    const List<t_A> *cur = this;
    const List<A> *cur_l_ = &l_;
    while (true) {
      auto &&_sv = *cur;
      if (bsl::holds_alternative<typename List<t_A>::Nil>(_sv.v())) {
        auto _value = List<bsl::pair<t_A, A>>::nil();
        (_write ? *(*_write = bsl::make_shared<List<bsl::pair<t_A, A>>>(
                        bsl::move(_value)))
                : _root.emplace(bsl::move(_value)));
        break;
      } else {
        const auto &[x, tl] = bsl::get<typename List<t_A>::Cons>(_sv.v());
        if (bsl::holds_alternative<typename List<A>::Nil>(cur_l_->v())) {
          auto _value = List<bsl::pair<t_A, A>>::nil();
          (_write ? *(*_write = bsl::make_shared<List<bsl::pair<t_A, A>>>(
                          bsl::move(_value)))
                  : _root.emplace(bsl::move(_value)));
          break;
        } else {
          const auto &[y, tl_] = bsl::get<typename List<A>::Cons>(cur_l_->v());
          auto _cell = typename List<bsl::pair<t_A, A>>::Cons(
              bsl::pair<t_A, A>(x, y), nullptr);
          List<bsl::pair<t_A, A>> &_node =
              _write ? *(*_write = bsl::make_shared<List<bsl::pair<t_A, A>>>(
                             bsl::move(_cell)))
                     : _root.emplace(bsl::move(_cell));
          _write =
              &bsl::get<typename List<bsl::pair<t_A, A>>::Cons>(_node.v_mut()).d_l;
          cur = tl.get();
          cur_l_ = tl_.get();
          continue;
        }
      }
    }
    return bsl::move(*_root);
  }

  /// find
  template <typename F0> bsl::optional<t_A> find(F0 &&f) const {
    // Tail recursion as a loop.
    const List<t_A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (bsl::holds_alternative<typename List<t_A>::Nil>(_sv.v())) {
        return bsl::optional<t_A>();
      } else {
        const auto &[x, tl] = bsl::get<typename List<t_A>::Cons>(_sv.v());
        if (f(x)) {
          return bsl::make_optional<t_A>(x);
        }
        cur = tl.get();
      }
    }
  }

  /// filter
  template <typename F0> List<t_A> filter(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    bsl::optional<List<t_A>> _root{};
    bsl::shared_ptr<List<t_A>> *_write = nullptr;
    const List<t_A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (bsl::holds_alternative<typename List<t_A>::Nil>(_sv.v())) {
        auto _value = List<t_A>::nil();
        (_write ? *(*_write = bsl::make_shared<List<t_A>>(bsl::move(_value)))
                : _root.emplace(bsl::move(_value)));
        break;
      } else {
        const auto &[x, l0] = bsl::get<typename List<t_A>::Cons>(_sv.v());
        if (f(x)) {
          auto _cell = typename List<t_A>::Cons(x, nullptr);
          List<t_A> &_node = _write ? *(*_write = bsl::make_shared<List<t_A>>(
                                            bsl::move(_cell)))
                                    : _root.emplace(bsl::move(_cell));
          _write = &bsl::get<typename List<t_A>::Cons>(_node.v_mut()).d_l;
          cur = l0.get();
          continue;
        }
        cur = l0.get();
        continue;
      }
    }
    return bsl::move(*_root);
  }

  template <typename A, typename F0>
    requires bsl::is_invocable_r_v<A, F0 &, t_A &, A &&>
  A fold_right(F0 &&f, A a0) const {
    const List<t_A> *_self = this;

    // Explicit stack for the non-tail recursion of fold_right.
    struct _call {
      const List<t_A> *_self;
    };

    struct _after_fold_right {
      t_A b;
    };

    using _frame = bsl::variant<_call, _after_fold_right>;
    A _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (bsl::holds_alternative<_call>(_popped)) {
        auto [_self] = bsl::move(bsl::get<_call>(_popped));
        _stack.pop_back();
        auto &&_sv = *_self;
        if (bsl::holds_alternative<typename List<t_A>::Nil>(_sv.v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = bsl::get<typename List<t_A>::Cons>(_sv.v());
          _stack.emplace_back(_after_fold_right{b});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [b] = bsl::move(bsl::get<_after_fold_right>(_popped));
        _stack.pop_back();
        _result = f(b, bsl::move(_result));
      }
    }
    return _result;
  }

  template <typename A> List<A> concat() const {
    const List<t_A> *_self = this;

    // Explicit stack for the non-tail recursion of concat.
    struct _call {
      const List<t_A> *_self;
    };

    struct _after_concat {
      List<A> x;
    };

    using _frame = bsl::variant<_call, _after_concat>;
    List<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (bsl::holds_alternative<_call>(_popped)) {
        auto [_self] = bsl::move(bsl::get<_call>(_popped));
        _stack.pop_back();
        auto &&_sv = *_self;
        if (bsl::holds_alternative<typename List<List<A>>::Nil>(_sv.v())) {
          _result = List<A>::nil();
        } else {
          const auto &[x, l0] = bsl::get<typename List<List<A>>::Cons>(_sv.v());
          _stack.emplace_back(_after_concat{x});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [x] = bsl::move(bsl::get<_after_concat>(_popped));
        _stack.pop_back();
        _result = x.app(bsl::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename F0>
    requires bsl::is_invocable_r_v<A, F0 &, const t_A &>
  List<A> map(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    bsl::optional<List<A>> _root{};
    bsl::shared_ptr<List<A>> *_write = nullptr;
    const List<t_A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (bsl::holds_alternative<typename List<t_A>::Nil>(_sv.v())) {
        auto _value = List<A>::nil();
        (_write ? *(*_write = bsl::make_shared<List<A>>(bsl::move(_value)))
                : _root.emplace(bsl::move(_value)));
        break;
      } else {
        const auto &[a, l0] = bsl::get<typename List<t_A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(f(a), nullptr);
        List<A> &_node =
            _write ? *(*_write = bsl::make_shared<List<A>>(bsl::move(_cell)))
                   : _root.emplace(bsl::move(_cell));
        _write = &bsl::get<typename List<A>::Cons>(_node.v_mut()).d_l;
        cur = l0.get();
        continue;
      }
    }
    return bsl::move(*_root);
  }

  unsigned int length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<t_A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (bsl::holds_alternative<typename List<t_A>::Nil>(_sv.v())) {
        unsigned int _result = 0u;
        while (_pending != 0) {
          _result = _result + 1;
          --_pending;
        }
        return _result;
      } else {
        const auto &[d_a0, l_] = bsl::get<typename List<t_A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }

  /// Concatenation of two lists
  List<t_A> app(List<t_A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    bsl::optional<List<t_A>> _root{};
    bsl::shared_ptr<List<t_A>> *_write = nullptr;
    const List<t_A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (bsl::holds_alternative<typename List<t_A>::Nil>(_sv.v())) {
        auto _value = bsl::move(m);
        (_write ? *(*_write = bsl::make_shared<List<t_A>>(bsl::move(_value)))
                : _root.emplace(bsl::move(_value)));
        break;
      } else {
        const auto &[a, l1] = bsl::get<typename List<t_A>::Cons>(_sv.v());
        auto _cell = typename List<t_A>::Cons(a, nullptr);
        List<t_A> &_node =
            _write ? *(*_write = bsl::make_shared<List<t_A>>(bsl::move(_cell)))
                   : _root.emplace(bsl::move(_cell));
        _write = &bsl::get<typename List<t_A>::Cons>(_node.v_mut()).d_l;
        cur = l1.get();
        continue;
      }
    }
    return bsl::move(*_root);
  }
};

struct ToString {
  template <typename A, typename B, typename F0, typename F1>
  static bsl::string pair_to_string(F0 &&p1, F1 &&p2,
                                    const bsl::pair<A, B> &x) {
    const auto &[a, b] = x;
    return (bsl::string("(") +
            (p1(a) + (bsl::string(", ") +
                      (p2(b) + bsl::string(")")).substr(0, 16777211))
                         .substr(0, 16777211))
                .substr(0, 16777211))
               .substr(0, 16777211);
  }

  template <typename A, typename F0>
    requires bsl::is_invocable_r_v<bsl::string, F0 &, const A &>
  static bsl::string intersperse(F0 &&p, const bsl::string &sep,
                                 const List<A> &l) {
    if (bsl::holds_alternative<typename List<A>::Nil>(l.v())) {
      return "";
    } else {
      const auto &[z, l_] = bsl::get<typename List<A>::Cons>(l.v());
      auto &&_sv = *l_;
      if (bsl::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return (sep + p(z)).substr(0, 16777211);
      } else {
        return (sep +
                (p(z) + intersperse<A>(p, sep, *l_)).substr(0,
                                                            16777211))
                   .substr(0, 16777211);
      }
    }
  }

  template <typename A, typename F0>
    requires bsl::is_invocable_r_v<bsl::string, F0 &, const A &>
  static bsl::string list_to_string(F0 &&p, const List<A> &l) {
    if (bsl::holds_alternative<typename List<A>::Nil>(l.v())) {
      return "[]";
    } else {
      const auto &[y, l_] = bsl::get<typename List<A>::Cons>(l.v());
      auto &&_sv = *l_;
      if (bsl::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return (bsl::string("[") +
                (p(y) + bsl::string("]")).substr(0, 16777211))
                   .substr(0, 16777211);
      } else {
        return (bsl::string("[") + (p(y) + (intersperse<A>(p, "; ", *l_) +
                                            bsl::string("]"))
                                               .substr(0, 16777211))
                                       .substr(0, 16777211))
                   .substr(0, 16777211);
      }
    }
  }
};

struct TopologicalSort {
  template <typename Node> using entry = bsl::pair<Node, List<Node>>;
  template <typename Node> using graph = List<entry<Node>>;
  template <typename Node> using order = List<List<Node>>;

  template <typename Node>
  static List<Node>
  get_elems(std::type_identity_t<crane::fn<bool(Node, Node)>> eqb_node,
            const List<bsl::pair<Node, Node>> &l) {
    List<Node> h = List<Node>::nil();
    // Tail recursion as a loop.
    List<Node> cur_h = bsl::move(h);
    const List<bsl::pair<Node, Node>> *cur_l0 = &l;
    while (true) {
      if (bsl::holds_alternative<typename List<bsl::pair<Node, Node>>::Nil>(
              cur_l0->v())) {
        return cur_h;
      } else {
        const auto &[p, l_] =
            bsl::get<typename List<bsl::pair<Node, Node>>::Cons>(cur_l0->v());
        const List<bsl::pair<Node, Node>> &l_value_ = *l_;
        const auto &[e1, e2] = p;
        bsl::optional<Node> f1 =
            cur_h.find([=](const Node &x) { return eqb_node(e1, x); });
        bsl::optional<Node> f2 =
            cur_h.find([=](const Node &x) { return eqb_node(e2, x); });
        if (f1.has_value()) {
          if (!f2.has_value()) {
            cur_h = List<Node>::cons(e2, bsl::move(cur_h));
          }
        } else if (f2.has_value()) {
          cur_h = List<Node>::cons(e1, bsl::move(cur_h));
        } else if (eqb_node(e1, e2)) {
          cur_h = List<Node>::cons(e1, bsl::move(cur_h));
        } else {
          cur_h = List<Node>::cons(e1, List<Node>::cons(e2, bsl::move(cur_h)));
        }
        cur_l0 = &l_value_;
      }
    }
  }

  template <typename Node>
  static entry<Node>
  make_entry(std::type_identity_t<crane::fn<bool(Node, Node)>> eqb_node,
             const List<bsl::pair<Node, Node>> &l, Node e) {
    return bsl::pair<Node, List<Node>>(
        e,
        l.template fold_right<List<Node>>(
            [=, eqb_node = std::move(eqb_node)](const bsl::pair<Node, Node> &x,
                                                List<Node> ret) -> List<Node> {
              if (eqb_node(e, x.first)) {
                return List<Node>::cons(x.second, bsl::move(ret));
              }
              return ret;
            },
            List<Node>::nil()));
  }

  template <typename Node>
  static graph<Node>
  make_graph(std::type_identity_t<crane::fn<bool(Node, Node)>> eqb_node,
             List<bsl::pair<Node, Node>> l) {
    List<Node> elems = get_elems<Node>(eqb_node, l);
    return elems.template fold_right<List<entry<Node>>>(
        [=, eqb_node = std::move(eqb_node), l = std::move(l)](
            Node e,
            const List<bsl::pair<Node, List<Node>>> &ret) {
          return List<entry<Node>>::cons(
              make_entry<Node>(eqb_node, l, bsl::move(e)), ret);
        },
        List<entry<Node>>::nil());
  }

  template <typename Node>
  static List<Node> graph_lookup(
      const std::type_identity_t<crane::fn<bool(Node, Node)>> &eqb_node,
      const Node &elem, const List<bsl::pair<Node, List<Node>>> &graph0) {
    auto _cs = graph0.find([=, elem = elem, eqb_node = eqb_node](
        const bsl::pair<Node, List<Node>> &entry0) {
      return eqb_node(elem, entry0.first);
    });
    if (_cs.has_value()) {
      const bsl::pair<Node, List<Node>> &p = *_cs;
      const auto &[_x, es] = p;
      return es;
    } else {
      return List<Node>::nil();
    }
  }

  template <typename Node>
  static bool
  contains(const std::type_identity_t<crane::fn<bool(Node, Node)>> &eqb_node,
           const Node &elem, const List<Node> &es) {
    auto _cs = es.find([=, elem = elem, eqb_node = eqb_node](const Node &x) {
      return eqb_node(elem, x);
    });
    if (_cs.has_value()) {
      return true;
    }
    return false;
  }

  template <typename Node, typename F0>
  static Node
  cycle_entry_aux(F0 &&eqb_node,
                  const List<bsl::pair<Node, List<Node>>> &graph0,
                  const List<Node> &seens, Node elem, unsigned int counter) {
    if (contains<Node>(eqb_node, elem, seens)) {
      return elem;
    }
    if (counter == 0) {
      return elem;
    }
    unsigned int c = counter - 1;
    List<Node> l = graph_lookup<Node>(eqb_node, elem, graph0);
    if (bsl::holds_alternative<typename List<Node>::Nil>(l.v_mut())) {
      return elem;
    } else {
      auto &[e_, d_a1] = bsl::get<typename List<Node>::Cons>(l.v_mut());
      return cycle_entry_aux<Node>(eqb_node, graph0,
                                   List<Node>::cons(bsl::move(elem), seens),
                                   bsl::move(e_), c);
    }
  }

  template <typename Node, typename F0>
  static bsl::optional<Node>
  cycle_entry(F0 &&eqb_node, const List<bsl::pair<Node, List<Node>>> &graph0) {
    if (bsl::holds_alternative<typename List<bsl::pair<Node, List<Node>>>::Nil>(
            graph0.v())) {
      return bsl::optional<Node>();
    } else {
      const auto &[e0, d_a1] = bsl::get<
          typename List<bsl::pair<Node, List<Node>>>::Cons>(graph0.v());
      const auto &[e, _x0] = e0;
      return bsl::make_optional<Node>(cycle_entry_aux<Node>(
          eqb_node, graph0, List<Node>::nil(), e, graph0.length()));
    }
  }

  template <typename Node, typename F0>
  static List<Node>
  cycle_extract_aux(F0 &&eqb_node,
                    const List<bsl::pair<Node, List<Node>>> &graph0,
                    unsigned int counter, const Node &elem, List<Node> cycl) {
    if (counter == 0) {
      return cycl;
    }
    unsigned int c = counter - 1;
    if (contains<Node>(eqb_node, elem, cycl)) {
      return cycl;
    }
    return graph_lookup<Node>(eqb_node, elem, graph0).template fold_right<
        List<Node>>(
        [=, graph0 = graph0](Node _x0, List<Node> _x1) -> List<Node> {
          return cycle_extract_aux<Node>(eqb_node, graph0, c, _x0, _x1);
        },
        List<Node>::cons(elem, bsl::move(cycl)));
  }

  template <typename Node, typename F0>
  static List<Node>
  cycle_extract(F0 &&eqb_node,
                const List<bsl::pair<Node, List<Node>>> &graph0) {
    auto _cs = cycle_entry<Node>(eqb_node, graph0);
    return _cs.has_value() ? cycle_extract_aux<Node>(eqb_node, graph0,
                                                     graph0.length(), *_cs,
                                                     List<Node>::nil())
                           : List<Node>::nil();
  }

  template <typename A> static bool null(const List<A> &xs) {
    if (bsl::holds_alternative<typename List<A>::Nil>(xs.v())) {
      return true;
    } else {
      return false;
    }
  }

  template <typename Node>
  static order<Node> topological_sort_aux(
      const std::type_identity_t<crane::fn<bool(Node, Node)>> &eqb_node,
      const List<bsl::pair<Node, List<Node>>> &graph0, unsigned int counter) {
    if (counter == 0) {
      return List<List<Node>>::nil();
    }
    unsigned int c = counter - 1;
    if (null<entry<Node>>(graph0)) {
      return List<List<Node>>::nil();
    }
    List<Node> mins =
        graph0.filter([](const bsl::pair<Node, List<Node>> &p) {
          return null<Node>(p.second);
        })
            .template map<Node>(
            [](bsl::pair<Node, List<Node>> _x0) -> Node { return _x0.first; });
    List<Node> mins_;
    if (null<Node>(mins)) {
      mins_ = cycle_extract<Node>(eqb_node, graph0);
    } else {
      mins_ = bsl::move(mins);
    }
    List<bsl::pair<Node, List<Node>>> rest = graph0.filter(
        [=, eqb_node = eqb_node](const bsl::pair<Node, List<Node>> &entry0) {
          return !contains<Node>(eqb_node, entry0.first, mins_);
        });
    List<bsl::pair<Node, List<Node>>> rest_ = rest.template map<
        bsl::pair<Node, List<Node>>>([=, eqb_node = eqb_node](
        const bsl::pair<Node, List<Node>> &entry0) {
      return bsl::pair<Node, List<Node>>(
          entry0.first,
          entry0.second.filter([=, eqb_node = eqb_node, mins_ = mins_](
              const Node &e) { return !contains<Node>(eqb_node, e, mins_); }));
    });
    return List<List<Node>>::cons(
        bsl::move(mins_), topological_sort_aux<Node>(eqb_node, rest_, c));
  }

  template <typename Node, typename F0>
  static List<List<Node>> topological_sort(F0 &&eqb_node,
                                           List<bsl::pair<Node, Node>> g) {
    List<bsl::pair<Node, List<Node>>> g_ =
        make_graph<Node>(eqb_node, bsl::move(g));
    return topological_sort_aux<Node>(eqb_node, g_, g_.length());
  }

  template <typename Node, typename F0>
  static order<Node>
  topological_sort_graph(F0 &&eqb_node,
                         const List<bsl::pair<Node, List<Node>>> &graph0) {
    return topological_sort_aux<Node>(eqb_node, graph0, graph0.length());
  }

  template <typename Node, typename F0>
  static List<bsl::pair<Node, unsigned int>>
  topological_rank_list(F0 &&eqb_node,
                        const List<bsl::pair<Node, List<Node>>> &graph0) {
    List<List<Node>> lorder = topological_sort_graph<Node>(eqb_node, graph0);
    return lorder.template combine<unsigned int>(
        ListDef::seq(0u, lorder.length()))
               .template map<List<bsl::pair<Node, unsigned int>>>(
        [](bsl::pair<List<Node>, unsigned int> x) {
          auto [fs, rk] = bsl::move(x);
          return fs.template map<bsl::pair<Node, unsigned int>>([=](
              const Node &f) { return bsl::pair<Node, unsigned int>(f, rk); });
        })
               .template concat<bsl::pair<Node, unsigned int>>();
  }
};
