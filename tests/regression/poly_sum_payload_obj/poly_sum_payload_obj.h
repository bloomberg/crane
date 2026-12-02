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

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    A a0;
  };

  struct Inr {
    B a0;
  };

  using variant_t = std::variant<Inl, Inr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum() {}

  explicit Sum(Inl _v) : v_(std::move(_v)) {}

  explicit Sum(Inr _v) : v_(std::move(_v)) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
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
};

/// Definition of ascii character as a 8 bits constructor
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

/// Implementation of string as list of ascii characters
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

  /// Length
  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const String *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<String::EmptyString>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, s_] = std::get<String::String0>(_sv.v());
        ++_pending;
        cur = s_.get();
      }
    }
  }

  /// Nth character of a string
  std::optional<Ascii> get(uint64_t n) const;
  /// `substring n m s` returns the substring of `s` that starts at position
  /// @p n and of length @p m; if this does not make sense it returns `""`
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

    template <typename P, typename F1> P tree_rec(P f, F1 &&f0) const {
      return this->template tree_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P tree_rect(P f, F1 &&f0) const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of tree_rect.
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
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[t0, n, t1] = std::get<tree::Node>(_sv.v());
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
          auto [t0, n, t1_ptr, tree_rect_result] =
              std::move(std::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t1 = *t1_ptr;
          _result =
              f0(*t0, std::move(tree_rect_result), n, t1, std::move(_result));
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
    constexpr static uint64_t sz(uint64_t n) { return n; }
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

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, T1 &&, A &>
    T1 pfold(F0 &&f, T1 acc) const {
      const ptree<A> *_self = this;

      // Explicit stack for the non-tail recursion of pfold.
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
          auto &&_sv = *_self;
          if (std::holds_alternative<typename ptree<A>::PLeaf>(_sv.v())) {
            _result = std::move(acc);
          } else {
            const auto &[l, x, r] = std::get<typename ptree<A>::PNode>(_sv.v());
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

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, A &>
    ptree<T1> pmap(F0 &&f) const {
      const ptree<A> *_self = this;

      // Explicit stack for the non-tail recursion of pmap.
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
          auto &&_sv = *_self;
          if (std::holds_alternative<typename ptree<A>::PLeaf>(_sv.v())) {
            _result = ptree<T1>::pleaf();
          } else {
            const auto &[l, x, r] = std::get<typename ptree<A>::PNode>(_sv.v());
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

    template <typename T1, typename F1> T1 ptree_rec(T1 f, F1 &&f0) const {
      return this->template ptree_rect<T1>(std::move(f), f0);
    }

    template <typename T1, typename F1> T1 ptree_rect(T1 f, F1 &&f0) const {
      const ptree<A> *_self = this;

      // Explicit stack for the non-tail recursion of ptree_rect.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_first_ptree_rect {
        std::shared_ptr<ptree<A>> p0;
        A y;
        const ptree<A> *p1;
      };

      struct _after_second_ptree_rect {
        std::shared_ptr<ptree<A>> p0;
        A y;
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
          auto &&_sv = *_self;
          if (std::holds_alternative<typename ptree<A>::PLeaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[p0, y, p1] =
                std::get<typename ptree<A>::PNode>(_sv.v());
            _stack.emplace_back(_after_first_ptree_rect{p0, y, p1.get()});
            _stack.emplace_back(_call{p0.get()});
          }
        } else if (std::holds_alternative<_after_first_ptree_rect>(_popped)) {
          auto [p0, y, p1_ptr] =
              std::move(std::get<_after_first_ptree_rect>(_popped));
          _stack.pop_back();
          const ptree<A> &p1 = *p1_ptr;
          _stack.emplace_back(_after_second_ptree_rect{
              std::move(p0), std::move(y), &p1, std::move(_result)});
          _stack.emplace_back(_call{p1_ptr});
        } else {
          auto [p0, y, p1_ptr, ptree_rect_result] =
              std::move(std::get<_after_second_ptree_rect>(_popped));
          _stack.pop_back();
          const ptree<A> &p1 = *p1_ptr;
          _result =
              f0(*p0, std::move(ptree_rect_result), y, p1, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct stream {
    // TYPES
    template <typename CraneS0 = stream> struct SCons_ {
      uint64_t a0;
      CraneS0 a1;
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

  template <typename SzI, typename A, typename F1>
    requires Sz<SzI, A>
  static String f2(const A &a20, F1 &&, const ptree<bool> &) {
    auto _once1 =
        ptree<Sum<tree, A>>::pnode(ptree<Sum<tree, A>>::pleaf(),
                                   Sum<tree, A>::inr(a20),
                                   ptree<Sum<tree, A>>::pleaf())
            .template pmap<uint64_t>([](Sum<tree, A>) {
          return UINT64_C(0);
        })
            .template pfold<uint64_t>(
            [](uint64_t, uint64_t) { return UINT64_C(0); },
            UINT64_C(0));
    return String::emptystring().substring(UINT64_C(0), _once1 % UINT64_C(4));
  }

  static inline const uint64_t t_5 = []() {
    return []() {
      String w111 = f2<sz_nat, uint64_t>(
          UINT64_C(0),
          [](uint64_t) { return sret<pt>(pt{UINT64_C(0), true}); },
          ptree<bool>::pleaf());
      return w111.length() * UINT64_C(13) + [&]() -> uint64_t {
        auto _cs = w111.get(UINT64_C(0));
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
  // Tail recursion as a loop.
  const String *cur = this;
  while (true) {
    auto &&_sv = *cur;
    if (std::holds_alternative<String::EmptyString>(_sv.v())) {
      return std::optional<Ascii>();
    } else {
      const auto &[c, s_] = std::get<String::String0>(_sv.v());
      if (n == 0) {
        return std::make_optional<Ascii>(c);
      }
      uint64_t n_ = n - 1;
      cur = s_.get();
      n = n_;
    }
  }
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
      auto &&_sv = *cur;
      if (std::holds_alternative<String::EmptyString>(_sv.v())) {
        auto _value = *cur;
        (_write ? *(*_write = std::make_shared<String>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[c, s_] = std::get<String::String0>(_sv.v());
        auto _cell = String::String0(c, nullptr);
        String &_node =
            _write ? *(*_write = std::make_shared<String>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<String::String0>(_node.v_mut()).a1;
        cur = s_.get();
        n = 0;
        m = m_;
        continue;
      }
    } else {
      uint64_t n_ = n - 1;
      auto &&_sv0 = *cur;
      if (std::holds_alternative<String::EmptyString>(_sv0.v())) {
        auto _value = *cur;
        (_write ? *(*_write = std::make_shared<String>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[_, s_] = std::get<String::String0>(_sv0.v());
        cur = s_.get();
        n = n_;
        continue;
      }
    }
  }
  return std::move(*_root);
}
