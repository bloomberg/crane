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
  /// `seq` computes the sequence of @p len contiguous integers that starts at
  /// @p start. For instance, `seq 2 3` is `2::3::4::nil`.
  static List<uint64_t> seq(uint64_t start, uint64_t len);
};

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

  /// `combine` is the opposite of `split`. Lists given to `combine` are meant
  /// to be of same length. If not, `combine` stops on the shorter list.
  template <typename T1>
  List<std::pair<A, T1>> combine(const List<T1> &l_) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<std::pair<A, T1>>> _root{};
    std::shared_ptr<List<std::pair<A, T1>>> *_write = nullptr;
    const List<A> *cur = this;
    const List<T1> *cur_l_ = &l_;
    while (true) {
      if (std::holds_alternative<Nil>(cur->v())) {
        auto _value = List<std::pair<A, T1>>::nil();
        (_write ? *(*_write = std::make_shared<List<std::pair<A, T1>>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      const auto &[x, tl] = std::get<Cons>(cur->v());
      if (std::holds_alternative<typename List<T1>::Nil>(cur_l_->v())) {
        auto _value = List<std::pair<A, T1>>::nil();
        (_write ? *(*_write = std::make_shared<List<std::pair<A, T1>>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      const auto &[y, tl_] = std::get<typename List<T1>::Cons>(cur_l_->v());
      auto _cell =
          typename List<std::pair<A, T1>>::Cons(std::make_pair(x, y), nullptr);
      List<std::pair<A, T1>> &_node =
          _write ? *(*_write = std::make_shared<List<std::pair<A, T1>>>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write =
          &std::get<typename List<std::pair<A, T1>>::Cons>(_node.v_mut()).l;
      cur = tl.get();
      cur_l_ = tl_.get();
    }
    return std::move(*_root);
  }

  /// `find`.
  template <typename F> std::optional<A> find(F &&f) const {
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[x, tl] = *c;
      if (f(x)) {
        return std::make_optional<A>(x);
      }
      cur = tl.get();
    }
    return std::optional<A>();
  }

  /// `filter`.
  template <typename F> List<A> filter(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[x, l0] = *c;
      if (f(x)) {
        auto _cell = Cons(x, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<Cons>(_node.v_mut()).l;
      }
      cur = l0.get();
    }
    auto _value = List<A>::nil();
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, A &, T1 &&>
  T1 fold_right(F &&f, T1 a0) const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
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
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = std::get<Cons>(_self->v());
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

    // _stack holds the calls still to run and the work left after each.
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
        if (std::holds_alternative<typename List<List<T1>>::Nil>(_self->v())) {
          _result = List<T1>::nil();
        } else {
          const auto &[x, l0] =
              std::get<typename List<List<T1>>::Cons>(_self->v());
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &>
  List<T1> map(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      auto _cell = typename List<T1>::Cons(f(a), nullptr);
      List<T1> &_node =
          _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
      cur = l0.get();
    }
    auto _value = List<T1>::nil();
    (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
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

struct ToString {
  template <typename A, typename B, typename F, typename G>
  static std::string pair_to_string(F &&p1, G &&p2, const std::pair<A, B> &x) {
    const auto &[a, b] = x;
    return ("(" + (p1(a) + (", " + (p2(b) + ")").substr(0, 16777211)).substr(
                                                0, 16777211))
                      .substr(0, 16777211))
        .substr(0, 16777211);
  }

  template <typename A, typename F>
    requires std::is_invocable_r_v<std::string, F &, const A &>
  static std::string intersperse(F &&p, const std::string &sep,
                                 const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return "";
    }
    const auto &[z, l_] = std::get<typename List<A>::Cons>(l.v());
    if (std::holds_alternative<typename List<A>::Nil>(l_->v())) {
      return (sep + p(z)).substr(0, 16777211);
    }
    return (sep +
            (p(z) + intersperse<A>(p, sep, *l_)).substr(0, 16777211))
        .substr(0, 16777211);
  }

  template <typename A, typename F>
    requires std::is_invocable_r_v<std::string, F &, const A &>
  static std::string list_to_string(F &&p, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return "[]";
    }
    const auto &[y, l_] = std::get<typename List<A>::Cons>(l.v());
    if (std::holds_alternative<typename List<A>::Nil>(l_->v())) {
      return ("[" + (p(y) + "]").substr(0, 16777211)).substr(0, 16777211);
    }
    return ("[" +
            (p(y) +
             (intersperse<A>(p, "; ", *l_) + "]").substr(0, 16777211))
                .substr(0, 16777211))
        .substr(0, 16777211);
  }
};

struct TopologicalSort {
  template <typename Node> using entry = std::pair<Node, List<Node>>;
  template <typename Node> using graph = List<entry<Node>>;
  template <typename Node> using order = List<List<Node>>;

  template <typename Node>
  static List<Node>
  get_elems(const std::type_identity_t<crane::fn<bool(Node, Node)>> &eqb_node,
            const List<std::pair<Node, Node>> &l) {
    List<Node> cur_h = List<Node>::nil();
    const List<std::pair<Node, Node>> *cur_l0 = &l;
    while (const auto *c =
               std::get_if<typename List<std::pair<Node, Node>>::Cons>(
                   &cur_l0->v())) {
      const auto &[p, l_] = *c;
      const auto &[e1, e2] = p;
      std::optional<Node> f1 = cur_h.find(
          [=, eqb_node = eqb_node](const Node &x) { return eqb_node(e1, x); });
      std::optional<Node> f2 = cur_h.find(
          [=, eqb_node = eqb_node](const Node &x) { return eqb_node(e2, x); });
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
      cur_l0 = l_.get();
    }
    return cur_h;
  }

  template <typename Node>
  static entry<Node>
  make_entry(const std::type_identity_t<crane::fn<bool(Node, Node)>> &eqb_node,
             const List<std::pair<Node, Node>> &l, const Node &e) {
    return std::make_pair(
        e, l.template fold_right<List<Node>>(
               [=, e = e, eqb_node = eqb_node](const std::pair<Node, Node> &x,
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
  make_graph(const std::type_identity_t<crane::fn<bool(Node, Node)>> &eqb_node,
             const List<std::pair<Node, Node>> &l) {
    List<Node> elems = get_elems<Node>(eqb_node, l);
    return elems.template fold_right<List<entry<Node>>>(
        [=, eqb_node = eqb_node, l = l](
            const Node &e,
            const List<std::pair<Node, List<Node>>> &ret) {
          return List<entry<Node>>::cons(make_entry<Node>(eqb_node, l, e), ret);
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
    return _cs.has_value();
  }

  template <typename Node, typename F>
  static Node
  cycle_entry_aux(F &&eqb_node, const List<std::pair<Node, List<Node>>> &graph0,
                  const List<Node> &seens, Node elem, uint64_t counter) {
    if (contains<Node>(eqb_node, elem, seens)) {
      return elem;
    }
    if (counter == 0) {
      return elem;
    }
    uint64_t c = counter - 1;
    List<Node> l = graph_lookup<Node>(eqb_node, elem, graph0);
    if (std::holds_alternative<typename List<Node>::Nil>(l.v())) {
      return elem;
    }
    auto &[e_, _] = std::get<typename List<Node>::Cons>(l.v_mut());
    return cycle_entry_aux<Node>(eqb_node, graph0,
                                 List<Node>::cons(std::move(elem), seens),
                                 std::move(e_), c);
  }

  template <typename Node, typename F>
  static std::optional<Node>
  cycle_entry(F &&eqb_node, const List<std::pair<Node, List<Node>>> &graph0) {
    if (std::holds_alternative<typename List<std::pair<Node, List<Node>>>::Nil>(
            graph0.v())) {
      return std::optional<Node>();
    }
    const auto &[e0, _] =
        std::get<typename List<std::pair<Node, List<Node>>>::Cons>(graph0.v());
    const auto &[e, _] = e0;
    return std::make_optional<Node>(cycle_entry_aux<Node>(
        eqb_node, graph0, List<Node>::nil(), e, graph0.length()));
  }

  template <typename Node, typename F>
  static List<Node>
  cycle_extract_aux(F &&eqb_node,
                    const List<std::pair<Node, List<Node>>> &graph0,
                    uint64_t counter, const Node &elem, List<Node> cycl) {
    if (counter == 0) {
      return cycl;
    }
    uint64_t c = counter - 1;
    if (contains<Node>(eqb_node, elem, cycl)) {
      return cycl;
    }
    return graph_lookup<Node>(eqb_node, elem, graph0)
        .template fold_right<List<Node>>(
            [=, graph0 = graph0](Node _x0, List<Node> _x1) -> List<Node> {
              return cycle_extract_aux<Node>(eqb_node, graph0, c, _x0,
                                             std::move(_x1));
            },
            List<Node>::cons(elem, std::move(cycl)));
  }

  template <typename Node, typename F>
  static List<Node>
  cycle_extract(F &&eqb_node, const List<std::pair<Node, List<Node>>> &graph0) {
    auto _cs = cycle_entry<Node>(eqb_node, graph0);
    return _cs.has_value() ? cycle_extract_aux<Node>(eqb_node, graph0,
                                                     graph0.length(), *_cs,
                                                     List<Node>::nil())
                           : List<Node>::nil();
  }

  template <typename A> static bool null(const List<A> &xs) {
    if (std::holds_alternative<typename List<A>::Nil>(xs.v())) {
      return true;
    }
    return false;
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
            .template map<Node>([](std::pair<Node, List<Node>> _x0) -> Node {
              return _x0.first;
            });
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

  template <typename Node, typename F>
  static List<List<Node>>
  topological_sort(F &&eqb_node, const List<std::pair<Node, Node>> &g) {
    List<std::pair<Node, List<Node>>> g_ = make_graph<Node>(eqb_node, g);
    return topological_sort_aux<Node>(eqb_node, g_, g_.length());
  }

  template <typename Node, typename F>
  static order<Node>
  topological_sort_graph(F &&eqb_node,
                         const List<std::pair<Node, List<Node>>> &graph0) {
    return topological_sort_aux<Node>(eqb_node, graph0, graph0.length());
  }

  template <typename Node, typename F>
  static List<std::pair<Node, uint64_t>>
  topological_rank_list(F &&eqb_node,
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
