#pragma once
/// @file

#include "crane_fn.h"
#include "lazy.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

template <typename A> struct List;
struct Ascii;

struct Ascii0 {
  static unsigned int N_of_digits(const List<bool> &l);
  static unsigned int N_of_ascii(const Ascii &a);
  static uint64_t nat_of_ascii(const Ascii &a);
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
};

/// Definition of ascii character as a 8 bits constructor.
struct Ascii {
  // DATA
  bool a0;
  bool a1;
  bool a2;
  bool a3;
  bool a4;
  bool a5;
  bool a6;
  bool a7;

  // ACCESSORS
  Ascii clone() const { return {a0, a1, a2, a3, a4, a5, a6, a7}; }

  // CREATORS
  static Ascii ascii0(bool a0, bool a1, bool a2, bool a3, bool a4, bool a5,
                      bool a6, bool a7) {
    return {a0, a1, a2, a3, a4, a5, a6, a7};
  }
};

/// Implementation of string as list of ascii characters.
struct String {
  // TYPES
  struct EmptyString {};

  struct String0 {
    Ascii a0;
    std::shared_ptr<String> a1;
  };

  using variant_t = std::variant<EmptyString, String0>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  String() {}

  explicit String(EmptyString _v) : v_(_v) {}

  explicit String(String0 _v) : v_(std::move(_v)) {}

  static String emptystring() { return String(EmptyString{}); }

  static String string0(Ascii a0, crane::shared_child_slot<String> a1) {
    return String(String0{std::move(a0), a1.take()});
  }

  // MANIPULATORS
  ~String() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<String> {
      if (auto *_alt = std::get_if<String0>(&_v)) {
        if (_alt->a1 && _alt->a1.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a1);
        }
      }
      return nullptr;
    };
    std::shared_ptr<String> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  String(const String &) = default;
  String &operator=(const String &) = default;
  String(String &&) = default;
  String &operator=(String &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  /// Length.
  uint64_t length() const {
    std::size_t _pending = 0;
    const String *cur = this;
    while (const auto *s = std::get_if<String0>(&cur->v())) {
      const auto &[_, s_] = *s;
      ++_pending;
      cur = s_.get();
    }
    return _pending;
  }

  /// Nth character of a string.
  std::optional<Ascii> get(uint64_t n) const;
  /// `substring n m s` returns the substring of `s` that starts at position
  /// @p n and of length @p m; if this does not make sense it returns `""`.
  String substring(uint64_t n, uint64_t m) const;
};

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane, round 17: generated program, shrunk by ephyra and
/// delta-reduced (unrelated-looking declarations kept are needed for the
/// trigger).
///
/// Fixed: in a constrained polymorphic definition, `pmap` over a
/// `ptree (sum tree A)` literal holding `inr a20` built `Sum<crane::obj, ...>`
/// where a `uint64_t` was expected ("no viable conversion from
/// 'Sum\<crane::obj, unsigned long long\>'"). The lambda
/// `fun y31 : sum tree A => 0` does not use its binder, and extraction gave a
/// lambda binder a fresh type, ignoring its annotation, so nothing said `tree`
/// and the literal's annotation was left open. Once a lambda's body is
/// extracted, what inference left open in its binder type is now filled from
/// the Rocq annotation, as a let's is (the same cause as
/// `snd_pair_poly_sum_scrutinee`, round 23).

template <typename I, typename A>
concept Sz = requires {
  { I::sz(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};

struct PolySumPayloadObj {
  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree> a0;
      uint64_t a1;
      std::shared_ptr<tree> a2;
    };

    using variant_t = std::variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(_v) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree leaf() { return tree(Leaf{}); }

    static tree node(crane::shared_child_slot<tree> a0, uint64_t a1,
                     crane::shared_child_slot<tree> a2) {
      return tree(Node{a0.take(), a1, a2.take()});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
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

    tree(const tree &) = default;
    tree &operator=(const tree &) = default;
    tree(tree &&) = default;
    tree &operator=(tree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F> P tree_rec(P leaf, F &&node) const {
      return this->template tree_rect<P>(std::move(leaf), node);
    }

    template <typename P, typename F> P tree_rect(P leaf, F &&node) const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
      };

      struct _after_first_tree_rect {
        std::shared_ptr<tree> t0;
        uint64_t n;
        const tree *t1;
      };

      struct _after_second_tree_rect {
        std::shared_ptr<tree> t0;
        uint64_t n;
        const tree *t1;
        P tree_rect_result;
      };

      using _frame =
          std::variant<_call, _after_first_tree_rect, _after_second_tree_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Leaf>(_self->v())) {
            _result = leaf;
          } else {
            const auto &[t0, n, t1] = std::get<Node>(_self->v());
            _stack.emplace_back(_after_first_tree_rect{t0, n, t1.get()});
            _stack.emplace_back(_call{t0.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
          auto [t0, n, t1_ptr] =
              std::move(std::get<_after_first_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t1 = *t1_ptr;
          _stack.emplace_back(_after_second_tree_rect{std::move(t0), n, &t1,
                                                      std::move(_result)});
          _stack.emplace_back(_call{t1_ptr});
        } else {
          const tree &t1 = *std::get<_after_second_tree_rect>(_popped).t1;
          auto [t0, n, _, tree_rect_result] =
              std::move(std::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          _result =
              node(*t0, std::move(tree_rect_result), n, t1, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct pt {
    uint64_t px;
    bool py;
  };

  struct sz_nat {
    static constexpr uint64_t sz(uint64_t n) { return n; }
  };

  static_assert(Sz<sz_nat, uint64_t>);

  template <typename A> struct ptree {
    // TYPES
    struct PLeaf {};

    struct PNode {
      std::shared_ptr<ptree<A>> a0;
      A a1;
      std::shared_ptr<ptree<A>> a2;
    };

    using variant_t = std::variant<PLeaf, PNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ptree() {}

    explicit ptree(PLeaf _v) : v_(_v) {}

    explicit ptree(PNode _v) : v_(std::move(_v)) {}

    static ptree<A> pleaf() { return ptree<A>(PLeaf{}); }

    static ptree<A> pnode(crane::shared_child_slot<ptree<A>> a0, A a1,
                          crane::shared_child_slot<ptree<A>> a2) {
      return ptree<A>(PNode{a0.take(), std::move(a1), a2.take()});
    }

    // MANIPULATORS
    ~ptree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<PLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<PNode>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<ptree<A>>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<PNode>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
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

    ptree(const ptree &) = default;
    ptree &operator=(const ptree &) = default;
    ptree(ptree &&) = default;
    ptree &operator=(ptree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, T1 &&, A &>
    T1 pfold(F &&f, T1 acc) const {
      const ptree<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const ptree<A> *_self;
        T1 acc;
      };

      struct _after_first_pfold {
        A x;
        const ptree<A> *r;
      };

      using _frame = std::variant<_call, _after_first_pfold>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, std::move(acc)});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, acc] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<PLeaf>(_self->v())) {
            _result = std::move(acc);
          } else {
            const auto &[l, x, r] = std::get<PNode>(_self->v());
            _stack.emplace_back(_after_first_pfold{x, r.get()});
            _stack.emplace_back(_call{l.get(), std::move(acc)});
          }
        } else {
          auto [x, r_ptr] = std::move(std::get<_after_first_pfold>(_popped));
          _stack.pop_back();
          const ptree<A> &r = *r_ptr;
          _stack.emplace_back(_call{r_ptr, f(std::move(_result), x)});
        }
      }
      return _result;
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, A &>
    ptree<T1> pmap(F &&f) const {
      const ptree<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_first_pmap {
        A x;
        const ptree<A> *r;
      };

      struct _after_second_pmap {
        A x;
        ptree<T1> pmap_result;
      };

      using _frame = std::variant<_call, _after_first_pmap, _after_second_pmap>;
      ptree<T1> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<PLeaf>(_self->v())) {
            _result = ptree<T1>::pleaf();
          } else {
            const auto &[l, x, r] = std::get<PNode>(_self->v());
            _stack.emplace_back(_after_first_pmap{x, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_pmap>(_popped)) {
          auto [x, r_ptr] = std::move(std::get<_after_first_pmap>(_popped));
          _stack.pop_back();
          const ptree<A> &r = *r_ptr;
          _stack.emplace_back(
              _after_second_pmap{std::move(x), std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [x, pmap_result] =
              std::move(std::get<_after_second_pmap>(_popped));
          _stack.pop_back();
          _result = ptree<T1>::pnode(std::move(pmap_result), f(x),
                                     std::move(_result));
        }
      }
      return _result;
    }

    template <typename T1, typename F> T1 ptree_rec(T1 pLeaf, F &&pNode) const {
      return this->template ptree_rect<T1>(std::move(pLeaf), pNode);
    }

    template <typename T1, typename F>
    T1 ptree_rect(T1 pLeaf, F &&pNode) const {
      const ptree<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_first_ptree_rect {
        std::shared_ptr<ptree<A>> p0;
        A a;
        const ptree<A> *p1;
      };

      struct _after_second_ptree_rect {
        std::shared_ptr<ptree<A>> p0;
        A a;
        const ptree<A> *p1;
        T1 ptree_rect_result;
      };

      using _frame = std::variant<_call, _after_first_ptree_rect,
                                  _after_second_ptree_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<PLeaf>(_self->v())) {
            _result = pLeaf;
          } else {
            const auto &[p0, a, p1] = std::get<PNode>(_self->v());
            _stack.emplace_back(_after_first_ptree_rect{p0, a, p1.get()});
            _stack.emplace_back(_call{p0.get()});
          }
        } else if (std::holds_alternative<_after_first_ptree_rect>(_popped)) {
          auto [p0, a, p1_ptr] =
              std::move(std::get<_after_first_ptree_rect>(_popped));
          _stack.pop_back();
          const ptree<A> &p1 = *p1_ptr;
          _stack.emplace_back(_after_second_ptree_rect{
              std::move(p0), std::move(a), &p1, std::move(_result)});
          _stack.emplace_back(_call{p1_ptr});
        } else {
          const ptree<A> &p1 = *std::get<_after_second_ptree_rect>(_popped).p1;
          auto [p0, a, _, ptree_rect_result] =
              std::move(std::get<_after_second_ptree_rect>(_popped));
          _stack.pop_back();
          _result = pNode(*p0, std::move(ptree_rect_result), a, p1,
                          std::move(_result));
        }
      }
      return _result;
    }
  };

  struct stream {
    // TYPES
    template <typename S0 = stream> struct SCons_ {
      uint64_t a0;
      S0 a1;
    };

    using SCons = SCons_<>;
    using variant_t = std::variant<SCons>;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    stream() {}

    explicit stream(SCons _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit stream(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static stream scons(uint64_t a0, stream a1) {
      return stream(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<0>, a0, std::move(a1)));
    }

    explicit stream(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

    template <typename F> static stream lazy_(F &&thunk) {
      return stream(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  template <typename A> using st = crane::fn<std::pair<A, uint64_t>(uint64_t)>;

  template <typename A> static st<A> sret(A a) {
    return [=, a = std::move(a)](uint64_t s) { return std::make_pair(a, s); };
  }

  template <typename SzI, typename A, typename F>
    requires Sz<SzI, A>
  static String f2(const A &, F &&, const ptree<bool> &) {
    return String::emptystring().substring(0, 0);
  }

  static inline const uint64_t t_5 = []() {
    return []() {
      String w111 = f2<sz_nat, uint64_t>(
          0,
          [](uint64_t) { return sret<pt>(pt{0, true}); },
          ptree<bool>::pleaf());
      return w111.length() * UINT64_C(13) + [&]() -> uint64_t {
        auto _cs = w111.get(0);
        if (_cs.has_value()) {
          const Ascii &c = *_cs;
          return Ascii0::nat_of_ascii(c);
        } else {
          return 0;
        }
      }();
    }();
  }();
};

inline std::optional<Ascii> String::get(uint64_t n) const {
  const String *cur = this;
  while (const auto *s = std::get_if<String::String0>(&cur->v())) {
    const auto &[c, s_] = *s;
    if (n == 0) {
      return std::make_optional<Ascii>(c);
    }
    uint64_t n_ = n - 1;
    cur = s_.get();
    n = n_;
  }
  return std::optional<Ascii>();
}

inline String String::substring(uint64_t n, uint64_t m) const {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<String> _root{};
  std::shared_ptr<String> *_write = nullptr;
  const String *cur = this;
  while (true) {
    if (n == 0) {
      if (m == 0) {
        auto _value = String::emptystring();
        (_write ? *(*_write = std::make_shared<String>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      uint64_t m_ = m - 1;
      if (std::holds_alternative<String::EmptyString>(cur->v())) {
        auto _value = *cur;
        (_write ? *(*_write = std::make_shared<String>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[c, s_] = std::get<String::String0>(cur->v());
        auto _cell = String::String0(c, nullptr);
        String &_node =
            _write ? *(*_write = std::make_shared<String>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<String::String0>(_node.v_mut()).a1;
        cur = s_.get();
        n = 0;
        m = m_;
      }
    } else {
      uint64_t n_ = n - 1;
      if (std::holds_alternative<String::EmptyString>(cur->v())) {
        auto _value = *cur;
        (_write ? *(*_write = std::make_shared<String>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[_, s_] = std::get<String::String0>(cur->v());
        cur = s_.get();
        n = n_;
      }
    }
  }
  return std::move(*_root);
}
