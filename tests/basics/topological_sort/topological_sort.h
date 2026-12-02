#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>

template <typename A> struct List;

struct ListDef {
  /// seq computes the sequence of @p len contiguous integers that starts at
  /// @p start. For instance, `seq 2 3` is `2::3::4::nil`.
  static List<uint64_t> seq(uint64_t start, uint64_t len);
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

  /// combine is the opposite of split. Lists given to combine are meant to be
  /// of same length. If not, combine stops on the shorter list
  template <typename T1>
  List<std::pair<A, T1>> combine(const List<T1> &l_) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<std::pair<A, T1>>> _root{};
    std::shared_ptr<List<std::pair<A, T1>>> *_write = nullptr;
    const List<A> *cur = this;
    const List<T1> *cur_l_ = &l_;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<std::pair<A, T1>>::nil();
        (_write ? *(*_write = std::make_shared<List<std::pair<A, T1>>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, tl] = std::get<typename List<A>::Cons>(_sv.v());
        if (std::holds_alternative<typename List<T1>::Nil>(cur_l_->v())) {
          auto _value = List<std::pair<A, T1>>::nil();
          (_write ? *(*_write = std::make_shared<List<std::pair<A, T1>>>(
                          std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[y, tl_] = std::get<typename List<T1>::Cons>(cur_l_->v());
          auto _cell = typename List<std::pair<A, T1>>::Cons(
              std::make_pair(x, y), nullptr);
          List<std::pair<A, T1>> &_node =
              _write ? *(*_write = std::make_shared<List<std::pair<A, T1>>>(
                             std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write =
              &std::get<typename List<std::pair<A, T1>>::Cons>(_node.v_mut()).l;
          cur = tl.get();
          cur_l_ = tl_.get();
          continue;
        }
      }
    }
    return std::move(*_root);
  }

  /// find
  template <typename F0> std::optional<A> find(F0 &&f) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return std::optional<A>();
      } else {
        const auto &[x, tl] = std::get<typename List<A>::Cons>(_sv.v());
        if (f(x)) {
          return std::make_optional<A>(x);
        }
        cur = tl.get();
      }
    }
  }

  /// filter
  template <typename F0> List<A> filter(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<A>::nil();
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, l0] = std::get<typename List<A>::Cons>(_sv.v());
        if (f(x)) {
          auto _cell = typename List<A>::Cons(x, nullptr);
          List<A> &_node =
              _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
          cur = l0.get();
          continue;
        }
        cur = l0.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, A &, T1 &&>
  T1 fold_right(F0 &&f, T1 a0) const {
    const List<A> *_self = this;

    // Explicit stack for the non-tail recursion of fold_right.
    struct _call {
      const List<A> *_self;
    };

    struct _after_fold_right {
      A b;
    };

    using _frame = std::variant<_call, _after_fold_right>;
    T1 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
          _stack.emplace_back(_after_fold_right{b});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [b] = std::move(std::get<_after_fold_right>(_popped));
        _stack.pop_back();
        _result = f(b, std::move(_result));
      }
    }
    return _result;
  }

  template <typename T1> List<T1> concat() const {
    const List<A> *_self = this;

    // Explicit stack for the non-tail recursion of concat.
    struct _call {
      const List<A> *_self;
    };

    struct _after_concat {
      List<T1> x;
    };

    using _frame = std::variant<_call, _after_concat>;
    List<T1> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<List<T1>>::Nil>(_sv.v())) {
          _result = List<T1>::nil();
        } else {
          const auto &[x, l0] =
              std::get<typename List<List<T1>>::Cons>(_sv.v());
          _stack.emplace_back(_after_concat{x});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_concat>(_popped));
        _stack.pop_back();
        _result = x.app(std::move(_result));
      }
    }
    return _result;
  }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const A &>
  List<T1> map(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<T1>::nil();
        (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l0] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<T1>::Cons(f(a), nullptr);
        List<T1> &_node =
            _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
        cur = l0.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }

  /// Concatenation of two lists
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(a, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur = l1.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct ToString {
  template <typename A, typename B, typename F0, typename F1>
  static std::string pair_to_string(F0 &&p1, F1 &&p2,
                                    const std::pair<A, B> &x) {
    const auto &[a, b] = x;
    return (std::string("(") +
            (p1(a) + (std::string(", ") +
                      (p2(b) + std::string(")")).substr(0, 16777211))
                         .substr(0, 16777211))
                .substr(0, 16777211))
               .substr(0, 16777211);
  }

  template <typename A, typename F0>
    requires std::is_invocable_r_v<std::string, F0 &, const A &>
  static std::string intersperse(F0 &&p, const std::string &sep,
                                 const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return "";
    } else {
      const auto &[z, l_] = std::get<typename List<A>::Cons>(l.v());
      auto &&_sv = *l_;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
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
    requires std::is_invocable_r_v<std::string, F0 &, const A &>
  static std::string list_to_string(F0 &&p, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return "[]";
    } else {
      const auto &[y, l_] = std::get<typename List<A>::Cons>(l.v());
      auto &&_sv = *l_;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return (std::string("[") +
                (p(y) + std::string("]")).substr(0, 16777211))
                   .substr(0, 16777211);
      } else {
        return (std::string("[") + (p(y) + (intersperse<A>(p, "; ", *l_) +
                                            std::string("]"))
                                               .substr(0, 16777211))
                                       .substr(0, 16777211))
                   .substr(0, 16777211);
      }
    }
  }
};

struct TopologicalSort {
  template <typename Node> using entry = std::pair<Node, List<Node>>;
  template <typename Node> using graph = List<entry<Node>>;
  template <typename Node> using order = List<List<Node>>;

  template <typename Node>
  static List<Node>
  get_elems(std::type_identity_t<crane::fn<bool(Node, Node)>> eqb_node,
            const List<std::pair<Node, Node>> &l) {
    List<Node> h = List<Node>::nil();
    // Tail recursion as a loop.
    List<Node> cur_h = std::move(h);
    const List<std::pair<Node, Node>> *cur_l0 = &l;
    while (true) {
      if (std::holds_alternative<typename List<std::pair<Node, Node>>::Nil>(
              cur_l0->v())) {
        return cur_h;
      } else {
        const auto &[p, l_] =
            std::get<typename List<std::pair<Node, Node>>::Cons>(cur_l0->v());
        const List<std::pair<Node, Node>> &l_value_ = *l_;
        const auto &[e1, e2] = p;
        std::optional<Node> f1 =
            cur_h.find([=](const Node &x) { return eqb_node(e1, x); });
        std::optional<Node> f2 =
            cur_h.find([=](const Node &x) { return eqb_node(e2, x); });
        if (f1.has_value()) {
          if (!f2.has_value()) {
            cur_h = List<Node>::cons(e2, std::move(cur_h));
          }
        } else if (f2.has_value()) {
          cur_h = List<Node>::cons(e1, std::move(cur_h));
        } else if (eqb_node(e1, e2)) {
          cur_h = List<Node>::cons(e1, std::move(cur_h));
        } else {
          cur_h = List<Node>::cons(e1, List<Node>::cons(e2, std::move(cur_h)));
        }
        cur_l0 = &l_value_;
      }
    }
  }

  template <typename Node>
  static entry<Node>
  make_entry(std::type_identity_t<crane::fn<bool(Node, Node)>> eqb_node,
             const List<std::pair<Node, Node>> &l, Node e) {
    return std::make_pair(
        e,
        l.template fold_right<List<Node>>(
            [=, eqb_node = std::move(eqb_node)](const std::pair<Node, Node> &x,
                                                List<Node> ret) -> List<Node> {
              if (eqb_node(e, x.first)) {
                return List<Node>::cons(x.second, std::move(ret));
              }
              return ret;
            },
            List<Node>::nil()));
  }

  template <typename Node>
  static graph<Node>
  make_graph(std::type_identity_t<crane::fn<bool(Node, Node)>> eqb_node,
             List<std::pair<Node, Node>> l) {
    List<Node> elems = get_elems<Node>(eqb_node, l);
    return elems.template fold_right<List<entry<Node>>>(
        [=, eqb_node = std::move(eqb_node), l = std::move(l)](
            Node e,
            const List<std::pair<Node, List<Node>>> &ret) {
          return List<entry<Node>>::cons(
              make_entry<Node>(eqb_node, l, std::move(e)), ret);
        },
        List<entry<Node>>::nil());
  }

  template <typename Node>
  static List<Node> graph_lookup(
      const std::type_identity_t<crane::fn<bool(Node, Node)>> &eqb_node,
      const Node &elem, const List<std::pair<Node, List<Node>>> &graph0) {
    auto _cs = graph0.find([=, elem = elem, eqb_node = eqb_node](
        const std::pair<Node, List<Node>> &entry0) {
      return eqb_node(elem, entry0.first);
    });
    if (_cs.has_value()) {
      const std::pair<Node, List<Node>> &p = *_cs;
      const auto &[_, es] = p;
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
                  const List<std::pair<Node, List<Node>>> &graph0,
                  const List<Node> &seens, Node elem, uint64_t counter) {
    if (contains<Node>(eqb_node, elem, seens)) {
      return elem;
    }
    if (counter == 0) {
      return elem;
    }
    uint64_t c = counter - 1;
    List<Node> l = graph_lookup<Node>(eqb_node, elem, graph0);
    if (std::holds_alternative<typename List<Node>::Nil>(l.v_mut())) {
      return elem;
    } else {
      auto &[e_, _] = std::get<typename List<Node>::Cons>(l.v_mut());
      return cycle_entry_aux<Node>(eqb_node, graph0,
                                   List<Node>::cons(std::move(elem), seens),
                                   std::move(e_), c);
    }
  }

  template <typename Node, typename F0>
  static std::optional<Node>
  cycle_entry(F0 &&eqb_node, const List<std::pair<Node, List<Node>>> &graph0) {
    if (std::holds_alternative<typename List<std::pair<Node, List<Node>>>::Nil>(
            graph0.v())) {
      return std::optional<Node>();
    } else {
      const auto &[e0, _] = std::get<
          typename List<std::pair<Node, List<Node>>>::Cons>(graph0.v());
      const auto &[e, _] = e0;
      return std::make_optional<Node>(cycle_entry_aux<Node>(
          eqb_node, graph0, List<Node>::nil(), e, graph0.length()));
    }
  }

  template <typename Node, typename F0>
  static List<Node>
  cycle_extract_aux(F0 &&eqb_node,
                    const List<std::pair<Node, List<Node>>> &graph0,
                    uint64_t counter, const Node &elem, List<Node> cycl) {
    if (counter == 0) {
      return cycl;
    }
    uint64_t c = counter - 1;
    if (contains<Node>(eqb_node, elem, cycl)) {
      return cycl;
    }
    return graph_lookup<Node>(eqb_node, elem, graph0).template fold_right<
        List<Node>>(
        [=, graph0 = graph0](Node _x0, List<Node> _x1) -> List<Node> {
          return cycle_extract_aux<Node>(eqb_node, graph0, c, _x0, _x1);
        },
        List<Node>::cons(elem, std::move(cycl)));
  }

  template <typename Node, typename F0>
  static List<Node>
  cycle_extract(F0 &&eqb_node,
                const List<std::pair<Node, List<Node>>> &graph0) {
    auto _cs = cycle_entry<Node>(eqb_node, graph0);
    return _cs.has_value() ? cycle_extract_aux<Node>(eqb_node, graph0,
                                                     graph0.length(), *_cs,
                                                     List<Node>::nil())
                           : List<Node>::nil();
  }

  template <typename A> static bool null(const List<A> &xs) {
    if (std::holds_alternative<typename List<A>::Nil>(xs.v())) {
      return true;
    } else {
      return false;
    }
  }

  template <typename Node>
  static order<Node> topological_sort_aux(
      const std::type_identity_t<crane::fn<bool(Node, Node)>> &eqb_node,
      const List<std::pair<Node, List<Node>>> &graph0, uint64_t counter) {
    if (counter == 0) {
      return List<List<Node>>::nil();
    }
    uint64_t c = counter - 1;
    if (null<entry<Node>>(graph0)) {
      return List<List<Node>>::nil();
    }
    List<Node> mins =
        graph0.filter([](const std::pair<Node, List<Node>> &p) {
          return null<Node>(p.second);
        })
            .template map<Node>(
            [](std::pair<Node, List<Node>> _x0) -> Node { return _x0.first; });
    List<Node> mins_;
    if (null<Node>(mins)) {
      mins_ = cycle_extract<Node>(eqb_node, graph0);
    } else {
      mins_ = std::move(mins);
    }
    List<std::pair<Node, List<Node>>> rest = graph0.filter(
        [=, eqb_node = eqb_node](const std::pair<Node, List<Node>> &entry0) {
          return !contains<Node>(eqb_node, entry0.first, mins_);
        });
    List<std::pair<Node, List<Node>>> rest_ = rest.template map<
        std::pair<Node, List<Node>>>([=, eqb_node = eqb_node](
        const std::pair<Node, List<Node>> &entry0) {
      return std::make_pair(
          entry0.first,
          entry0.second.filter([=, eqb_node = eqb_node, mins_ = mins_](
              const Node &e) { return !contains<Node>(eqb_node, e, mins_); }));
    });
    return List<List<Node>>::cons(
        std::move(mins_), topological_sort_aux<Node>(eqb_node, rest_, c));
  }

  template <typename Node, typename F0>
  static List<List<Node>> topological_sort(F0 &&eqb_node,
                                           List<std::pair<Node, Node>> g) {
    List<std::pair<Node, List<Node>>> g_ =
        make_graph<Node>(eqb_node, std::move(g));
    return topological_sort_aux<Node>(eqb_node, g_, g_.length());
  }

  template <typename Node, typename F0>
  static order<Node>
  topological_sort_graph(F0 &&eqb_node,
                         const List<std::pair<Node, List<Node>>> &graph0) {
    return topological_sort_aux<Node>(eqb_node, graph0, graph0.length());
  }

  template <typename Node, typename F0>
  static List<std::pair<Node, uint64_t>>
  topological_rank_list(F0 &&eqb_node,
                        const List<std::pair<Node, List<Node>>> &graph0) {
    List<List<Node>> lorder = topological_sort_graph<Node>(eqb_node, graph0);
    return lorder.template combine<uint64_t>(ListDef::seq(0,
                                                          lorder.length()))
               .template map<List<std::pair<Node, uint64_t>>>(
        [](std::pair<List<Node>, uint64_t> x) {
          auto [fs, rk] = std::move(x);
          return fs.template map<std::pair<Node, uint64_t>>(
              [=](const Node &f) { return std::make_pair(f, rk); });
        })
               .template concat<std::pair<Node, uint64_t>>();
  }
};
