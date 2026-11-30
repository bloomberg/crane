#pragma once
/// @file
/// `Set Crane FastVariant`: every inductive's alternatives in `crane::variant`.
/// Covers a value-type inductive and its matches, a loopified function (whose
/// frames are a variant too), a coinductive (whose lazy cell holds one), and
/// the driver's own matches through the `crane::` accessors.

#include "crane_fn.h"
#include "crane_variant.h"
#include "fn.h"
#include "lazy.h"
#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>

template <typename A> struct List;

/// Polymorphic lists and some operations
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = crane::variant<Nil, Cons>;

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
          if (crane::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                crane::get<typename List<CraneU>::Cons>(_other.v());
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
      if (auto *_alt = crane::get_if<Cons>(&_v)) {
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, A &, T1 &&>
  T1 fold_right(F0 &&f, T1 a0) const {
    const List<A> *_self = this;

    // Explicit stack replaces the non-tail recursion of fold_right: _call
    // frames are pending calls, _after frames resume a caller.
    struct _call {
      const List<A> *_self;
    };

    struct _after_fold_right_in_Cons {
      A a1;
    };

    using _frame = crane::variant<_call, _after_fold_right_in_Cons>;
    T1 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (crane::holds_alternative<_call>(_popped)) {
        auto _f = std::move(crane::get<_call>(_popped));
        _stack.pop_back();
        const List<A> *_self = _f._self;
        auto &&_sv = *_self;
        if (crane::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = a0;
        } else {
          const auto &[a1, a2] = crane::get<typename List<A>::Cons>(_sv.v());
          _stack.emplace_back(_after_fold_right_in_Cons{a1});
          _stack.emplace_back(_call{crane_raw(a2)});
        }
      } else {
        auto _f = std::move(crane::get<_after_fold_right_in_Cons>(_popped));
        _stack.pop_back();
        auto a1 = std::move(_f.a1);
        _result = f(a1, std::move(_result));
      }
    }
    return _result;
  }
};

struct FastVariant {
  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree> a0;
      uint64_t a1;
      std::shared_ptr<tree> a2;
    };

    using variant_t = crane::variant<Leaf, Node>;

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
      if (crane::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = crane::get_if<Node>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = crane::get_if<Node>(&_v)) {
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

    uint64_t size() const {
      const tree *_self = this;

      // Explicit stack replaces the non-tail recursion of size: _call frames
      // are pending calls, _after frames resume a caller.
      struct _call {
        const tree *_self;
      };

      struct _after_size_in_Node {
        const tree *a2;
      };

      struct _after_size_in_Node_2 {
        uint64_t _tmp2;
      };

      using _frame =
          crane::variant<_call, _after_size_in_Node, _after_size_in_Node_2>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (crane::holds_alternative<_call>(_popped)) {
          auto _f = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          const tree *_self = _f._self;
          auto &&_sv = *_self;
          if (crane::holds_alternative<typename tree::Leaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[a0, _, a2] = crane::get<typename tree::Node>(_sv.v());
            _stack.emplace_back(_after_size_in_Node{crane_raw(a2)});
            _stack.emplace_back(_call{crane_raw(a0)});
          }
        } else if (crane::holds_alternative<_after_size_in_Node>(_popped)) {
          auto _f = std::move(crane::get<_after_size_in_Node>(_popped));
          _stack.pop_back();
          const tree &a2 = *_f.a2;
          _stack.emplace_back(_after_size_in_Node_2{_result});
          _stack.emplace_back(_call{_f.a2});
        } else {
          auto _f = std::move(crane::get<_after_size_in_Node_2>(_popped));
          _stack.pop_back();
          _result = ((_f._tmp2 + _result) + 1);
        }
      }
      return _result;
    }

    uint64_t sum() const {
      const tree *_self = this;

      // Explicit stack replaces the non-tail recursion of sum: _call frames are
      // pending calls, _after frames resume a caller.
      struct _call {
        const tree *_self;
      };

      struct _after_sum_in_Node {
        uint64_t a1;
        const tree *a2;
      };

      struct _after_sum_in_Node_2 {
        uint64_t a1;
        uint64_t _tmp2;
      };

      using _frame =
          crane::variant<_call, _after_sum_in_Node, _after_sum_in_Node_2>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (crane::holds_alternative<_call>(_popped)) {
          auto _f = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          const tree *_self = _f._self;
          auto &&_sv = *_self;
          if (crane::holds_alternative<typename tree::Leaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[a0, a1, a2] = crane::get<typename tree::Node>(_sv.v());
            _stack.emplace_back(_after_sum_in_Node{a1, crane_raw(a2)});
            _stack.emplace_back(_call{crane_raw(a0)});
          }
        } else if (crane::holds_alternative<_after_sum_in_Node>(_popped)) {
          auto _f = std::move(crane::get<_after_sum_in_Node>(_popped));
          _stack.pop_back();
          uint64_t a1 = _f.a1;
          const tree &a2 = *_f.a2;
          _stack.emplace_back(_after_sum_in_Node_2{a1, _result});
          _stack.emplace_back(_call{_f.a2});
        } else {
          auto _f = std::move(crane::get<_after_sum_in_Node_2>(_popped));
          _stack.pop_back();
          uint64_t a1 = _f.a1;
          _result = _f._tmp2 + a1 + _result;
        }
      }
      return _result;
    }

    tree insert(uint64_t x) const {
      const tree *_self = this;

      // Explicit stack replaces the non-tail recursion of insert: _call frames
      // are pending calls, _after frames resume a caller.
      struct _call {
        const tree *_self;
      };

      struct _after_insert_in_false {
        std::shared_ptr<tree> a0;
        uint64_t a1;
      };

      struct _after_insert_in_true {
        uint64_t a1;
        std::shared_ptr<tree> a2;
      };

      using _frame =
          crane::variant<_call, _after_insert_in_false, _after_insert_in_true>;
      tree _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (crane::holds_alternative<_call>(_popped)) {
          auto _f = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          const tree *_self = _f._self;
          auto &&_sv = *_self;
          if (crane::holds_alternative<typename tree::Leaf>(_sv.v())) {
            _result = tree::node(tree::leaf(), x, tree::leaf());
          } else {
            const auto &[a0, a1, a2] = crane::get<typename tree::Node>(_sv.v());
            if (x <= a1) {
              _stack.emplace_back(_after_insert_in_true{a1, a2});
              _stack.emplace_back(_call{crane_raw(a0)});
            } else {
              _stack.emplace_back(_after_insert_in_false{a0, a1});
              _stack.emplace_back(_call{crane_raw(a2)});
            }
          }
        } else if (crane::holds_alternative<_after_insert_in_false>(_popped)) {
          auto _f = std::move(crane::get<_after_insert_in_false>(_popped));
          _stack.pop_back();
          std::shared_ptr<tree> a0 = std::move(_f.a0);
          uint64_t a1 = _f.a1;
          _result = tree::node(crane::shared_child(a0), a1, std::move(_result));
        } else {
          auto _f = std::move(crane::get<_after_insert_in_true>(_popped));
          _stack.pop_back();
          uint64_t a1 = _f.a1;
          std::shared_ptr<tree> a2 = std::move(_f.a2);
          _result = tree::node(std::move(_result), a1, crane::shared_child(a2));
        }
      }
      return _result;
    }

    template <typename T1, typename F1> T1 tree_rec(T1 f, F1 &&f0) const {
      return this->template tree_rect<T1>(std::move(f), f0);
    }

    template <typename T1, typename F1> T1 tree_rect(T1 f, F1 &&f0) const {
      const tree *_self = this;

      // Explicit stack replaces the non-tail recursion of tree_rect: _call
      // frames are pending calls, _after frames resume a caller.
      struct _call {
        const tree *_self;
      };

      struct _after_tree_rect_in_Node {
        std::shared_ptr<tree> a0;
        uint64_t a1;
        const tree *a2;
      };

      struct _after_tree_rect_in_Node_2 {
        std::shared_ptr<tree> a0;
        uint64_t a1;
        const tree *a2;
        T1 _tmp2;
      };

      using _frame = crane::variant<_call, _after_tree_rect_in_Node,
                                    _after_tree_rect_in_Node_2>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (crane::holds_alternative<_call>(_popped)) {
          auto _f = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          const tree *_self = _f._self;
          auto &&_sv = *_self;
          if (crane::holds_alternative<typename tree::Leaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[a0, a1, a2] = crane::get<typename tree::Node>(_sv.v());
            _stack.emplace_back(_after_tree_rect_in_Node{a0, a1,
                                                         crane_raw(a2)});
            _stack.emplace_back(_call{crane_raw(a0)});
          }
        } else if (crane::holds_alternative<_after_tree_rect_in_Node>(_popped)) {
          auto _f = std::move(crane::get<_after_tree_rect_in_Node>(_popped));
          _stack.pop_back();
          std::shared_ptr<tree> a0 = std::move(_f.a0);
          uint64_t a1 = _f.a1;
          const tree &a2 = *_f.a2;
          _stack.emplace_back(_after_tree_rect_in_Node_2{std::move(a0), a1, &a2,
                                                         std::move(_result)});
          _stack.emplace_back(_call{_f.a2});
        } else {
          auto _f = std::move(crane::get<_after_tree_rect_in_Node_2>(_popped));
          _stack.pop_back();
          std::shared_ptr<tree> a0 = std::move(_f.a0);
          uint64_t a1 = _f.a1;
          const tree &a2 = *_f.a2;
          _result = f0(*a0, std::move(_f._tmp2), a1, a2, std::move(_result));
        }
      }
      return _result;
    }
  };

  static tree build(const List<uint64_t> &l);

  struct shape {
    // TYPES
    struct Circle {
      uint64_t a0;
    };

    struct Rect {
      uint64_t a0;
      uint64_t a1;
    };

    struct Empty {};

    using variant_t = crane::variant<Circle, Rect, Empty>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    shape() {}

    explicit shape(Circle _v) : v_(std::move(_v)) {}

    explicit shape(Rect _v) : v_(std::move(_v)) {}

    explicit shape(Empty _v) : v_(_v) {}

    static shape circle(uint64_t a0) { return shape(Circle{a0}); }

    static shape rect(uint64_t a0, uint64_t a1) { return shape(Rect{a0, a1}); }

    static shape empty() { return shape(Empty{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t area() const {
      if (crane::holds_alternative<typename shape::Circle>(this->v())) {
        const auto &[a0] = crane::get<typename shape::Circle>(this->v());
        return 3 * a0 * a0;
      } else if (crane::holds_alternative<typename shape::Rect>(this->v())) {
        const auto &[a0, a1] = crane::get<typename shape::Rect>(this->v());
        return a0 * a1;
      } else {
        return 0;
      }
    }

    template <typename T1, typename F0, typename F1>
    T1 shape_rec(F0 &&f, F1 &&f0, T1 f1) const {
      return this->template shape_rect<T1>(f, f0, std::move(f1));
    }

    template <typename T1, typename F0, typename F1>
      requires std::is_invocable_r_v<T1, F0 &, const uint64_t &> &&
               std::is_invocable_r_v<T1, F1 &, const uint64_t &,
                                     const uint64_t &>
    T1 shape_rect(F0 &&f, F1 &&f0, T1 f1) const {
      if (crane::holds_alternative<typename shape::Circle>(this->v())) {
        const auto &[a0] = crane::get<typename shape::Circle>(this->v());
        return f(a0);
      } else if (crane::holds_alternative<typename shape::Rect>(this->v())) {
        const auto &[a0, a1] = crane::get<typename shape::Rect>(this->v());
        return f0(a0, a1);
      } else {
        return f1;
      }
    }
  };

  struct stream {
    // TYPES
    template <typename CraneS0 = stream> struct Cons_ {
      uint64_t a0;
      CraneS0 a1;
    };

    using Cons = Cons_<>;
    using variant_t = crane::variant<Cons>;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    stream() {}

    explicit stream(Cons _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit stream(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static stream cons(uint64_t a0, stream a1) {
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

  static stream from(uint64_t n);
  static List<uint64_t> take(uint64_t n, const stream &s);
  static inline const tree sample = build(List<uint64_t>::cons(
      UINT64_C(5),
      List<uint64_t>::cons(
          UINT64_C(2),
          List<uint64_t>::cons(
              UINT64_C(8),
              List<uint64_t>::cons(
                  UINT64_C(1),
                  List<uint64_t>::cons(
                      UINT64_C(9),
                      List<uint64_t>::cons(UINT64_C(3),
                                           List<uint64_t>::nil())))))));
  static inline const List<shape> shapes = List<shape>::cons(
      shape::circle(UINT64_C(2)),
      List<shape>::cons(shape::rect(UINT64_C(3), UINT64_C(4)),
                        List<shape>::cons(shape::empty(), List<shape>::nil())));
  static inline const List<uint64_t> first_three =
      take(UINT64_C(3), from(UINT64_C(10)));
};
