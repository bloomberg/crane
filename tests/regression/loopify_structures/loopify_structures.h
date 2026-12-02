#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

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

/// Nested and complex data structures.
struct LoopifyStructures {
  /// Nested list: elements or nested lists.
  struct nested {
    // TYPES
    struct Elem {
      uint64_t a0;
    };

    struct NList {
      std::shared_ptr<List<nested>> a0;
    };

    using variant_t = std::variant<Elem, NList>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    nested() {}

    explicit nested(Elem _v) : v_(std::move(_v)) {}

    explicit nested(NList _v) : v_(std::move(_v)) {}

    static nested elem(uint64_t a0) { return nested(Elem{a0}); }

    static nested nlist(List<nested> a0) {
      return nested(NList{std::make_shared<List<nested>>(std::move(a0))});
    }

    // MANIPULATORS
    ~nested() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Elem>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<nested>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<NList>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a0.get();
            while (std::holds_alternative<List<nested>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<nested>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<nested>(std::move(_lc.a)));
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

    nested(const nested &) = default;
    nested &operator=(const nested &) = default;
    nested(nested &&) = default;
    nested &operator=(nested &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// `nested_flatten n` flattens to a regular list.
    List<uint64_t> nested_flatten() const {
      if (std::holds_alternative<nested::Elem>(this->v())) {
        const auto &[x] = std::get<nested::Elem>(this->v());
        return List<uint64_t>::cons(x, List<uint64_t>::nil());
      } else {
        const auto &[lst] = std::get<nested::NList>(this->v());
        return flatten_nested_list_fuel(1000, *lst);
      }
    }

    /// `nested_depth n` computes maximum nesting depth.
    uint64_t nested_depth() const {
      if (std::holds_alternative<nested::Elem>(this->v())) {
        return 0;
      } else {
        const auto &[lst] = std::get<nested::NList>(this->v());
        return depth_nested_list_fuel(1000, *lst) + 1;
      }
    }

    /// `nested_sum n` sums all elements in a nested structure.
    uint64_t nested_sum() const {
      if (std::holds_alternative<nested::Elem>(this->v())) {
        const auto &[x] = std::get<nested::Elem>(this->v());
        return x;
      } else {
        const auto &[lst] = std::get<nested::NList>(this->v());
        return sum_nested_list_fuel(1000, *lst);
      }
    }

    template <typename P, typename F0, typename F1>
    P nested_rec(F0 &&f, F1 &&f0) const {
      return this->template nested_rect<P>(f, f0);
    }

    template <typename P, typename F0, typename F1>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P nested_rect(F0 &&f, F1 &&f0) const {
      if (std::holds_alternative<nested::Elem>(this->v())) {
        const auto &[n0] = std::get<nested::Elem>(this->v());
        return f(n0);
      } else {
        const auto &[l] = std::get<nested::NList>(this->v());
        return f0(*l);
      }
    }
  };

  /// Helper: sum all elements in a list of nested structures. Handles both tree
  /// and list levels in one function for full loopification.
  static uint64_t sum_nested_list_fuel(uint64_t fuel, const List<nested> &l);
  /// Helper: compute max depth among a list of nested structures.
  static uint64_t depth_nested_list_fuel(uint64_t fuel, const List<nested> &l);
  /// Helper: flatten a list of nested structures to a flat list of nats.
  static List<uint64_t> flatten_nested_list_fuel(uint64_t fuel,
                                                 const List<nested> &l);

  /// Quadtree: leaf or 4-way branch.
  struct quadtree {
    // TYPES
    struct QLeaf {
      uint64_t a0;
    };

    struct Quad {
      std::shared_ptr<quadtree> a0;
      std::shared_ptr<quadtree> a1;
      std::shared_ptr<quadtree> a2;
      std::shared_ptr<quadtree> a3;
    };

    using variant_t = std::variant<QLeaf, Quad>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    quadtree() {}

    explicit quadtree(QLeaf _v) : v_(std::move(_v)) {}

    explicit quadtree(Quad _v) : v_(std::move(_v)) {}

    static quadtree qleaf(uint64_t a0) { return quadtree(QLeaf{a0}); }

    static quadtree quad(crane::shared_child_slot<quadtree> a0,
                         crane::shared_child_slot<quadtree> a1,
                         crane::shared_child_slot<quadtree> a2,
                         crane::shared_child_slot<quadtree> a3) {
      return quadtree(Quad{a0.take(), a1.take(), a2.take(), a3.take()});
    }

    // MANIPULATORS
    ~quadtree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<QLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Quad>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1) ||
              (_alt->a3 && _alt->a3.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<quadtree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Quad>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
          }
          if (_alt->a3 && _alt->a3.use_count() == 1) {
            _stack.push_back(std::move(_alt->a3));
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

    quadtree(const quadtree &) = default;
    quadtree &operator=(const quadtree &) = default;
    quadtree(quadtree &&) = default;
    quadtree &operator=(quadtree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// `quad_map f t` applies function to all leaves.
    ///
    /// @tparam F0 callable for parameter @p f
    template <typename F0>
      requires std::is_invocable_r_v<uint64_t, F0 &, const uint64_t &>
    quadtree quad_map(F0 &&f) const {
      const quadtree *_self = this;

      // Explicit stack for the non-tail recursion of quad_map.
      struct _call {
        const quadtree *_self;
      };

      struct _after_first_quad_map {
        const quadtree *ne;
        const quadtree *sw;
        const quadtree *se;
      };

      struct _after_second_quad_map {
        const quadtree *sw;
        const quadtree *se;
        quadtree quad_map_result;
      };

      struct _after_third_quad_map {
        const quadtree *se;
        quadtree quad_map_result_0;
        quadtree quad_map_result_1;
      };

      struct _after_fourth_quad_map {
        quadtree quad_map_result_0;
        quadtree quad_map_result_1;
        quadtree quad_map_result_2;
      };

      using _frame =
          std::variant<_call, _after_first_quad_map, _after_second_quad_map,
                       _after_third_quad_map, _after_fourth_quad_map>;
      quadtree _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<quadtree::QLeaf>(_sv.v())) {
            const auto &[x] = std::get<quadtree::QLeaf>(_sv.v());
            _result = quadtree::qleaf(f(x));
          } else {
            const auto &[nw, ne, sw, se] = std::get<quadtree::Quad>(_sv.v());
            _stack.emplace_back(
                _after_first_quad_map{ne.get(), sw.get(), se.get()});
            _stack.emplace_back(_call{nw.get()});
          }
        } else if (std::holds_alternative<_after_first_quad_map>(_popped)) {
          auto [ne_ptr, sw_ptr, se_ptr] =
              std::move(std::get<_after_first_quad_map>(_popped));
          _stack.pop_back();
          const quadtree &ne = *ne_ptr;
          const quadtree &sw = *sw_ptr;
          const quadtree &se = *se_ptr;
          _stack.emplace_back(
              _after_second_quad_map{&sw, &se, std::move(_result)});
          _stack.emplace_back(_call{ne_ptr});
        } else if (std::holds_alternative<_after_second_quad_map>(_popped)) {
          auto [sw_ptr, se_ptr, quad_map_result] =
              std::move(std::get<_after_second_quad_map>(_popped));
          _stack.pop_back();
          const quadtree &sw = *sw_ptr;
          const quadtree &se = *se_ptr;
          _stack.emplace_back(_after_third_quad_map{
              &se, std::move(quad_map_result), std::move(_result)});
          _stack.emplace_back(_call{sw_ptr});
        } else if (std::holds_alternative<_after_third_quad_map>(_popped)) {
          auto [se_ptr, quad_map_result_0, quad_map_result_1] =
              std::move(std::get<_after_third_quad_map>(_popped));
          _stack.pop_back();
          const quadtree &se = *se_ptr;
          _stack.emplace_back(_after_fourth_quad_map{
              std::move(quad_map_result_0), std::move(quad_map_result_1),
              std::move(_result)});
          _stack.emplace_back(_call{se_ptr});
        } else {
          auto [quad_map_result_0, quad_map_result_1, quad_map_result_2] =
              std::move(std::get<_after_fourth_quad_map>(_popped));
          _stack.pop_back();
          _result = quadtree::quad(
              std::move(quad_map_result_0), std::move(quad_map_result_1),
              std::move(quad_map_result_2), std::move(_result));
        }
      }
      return _result;
    }

    /// `quad_depth t` computes quadtree depth.
    uint64_t quad_depth() const {
      const quadtree *_self = this;

      // Explicit stack for the non-tail recursion of quad_depth.
      struct _call {
        const quadtree *_self;
      };

      struct _after_first_quad_depth {
        const quadtree *ne;
        const quadtree *sw;
        const quadtree *se;
      };

      struct _after_second_quad_depth {
        const quadtree *sw;
        const quadtree *se;
        uint64_t quad_depth_result;
      };

      struct _after_third_quad_depth {
        const quadtree *se;
        uint64_t quad_depth_result_0;
        uint64_t quad_depth_result_1;
      };

      struct _after_fourth_quad_depth {
        uint64_t quad_depth_result_0;
        uint64_t quad_depth_result_1;
        uint64_t quad_depth_result_2;
      };

      using _frame =
          std::variant<_call, _after_first_quad_depth, _after_second_quad_depth,
                       _after_third_quad_depth, _after_fourth_quad_depth>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<quadtree::QLeaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[nw, ne, sw, se] = std::get<quadtree::Quad>(_sv.v());
            _stack.emplace_back(
                _after_first_quad_depth{ne.get(), sw.get(), se.get()});
            _stack.emplace_back(_call{nw.get()});
          }
        } else if (std::holds_alternative<_after_first_quad_depth>(_popped)) {
          auto [ne_ptr, sw_ptr, se_ptr] =
              std::move(std::get<_after_first_quad_depth>(_popped));
          _stack.pop_back();
          const quadtree &ne = *ne_ptr;
          const quadtree &sw = *sw_ptr;
          const quadtree &se = *se_ptr;
          uint64_t d1 = _result;
          _stack.emplace_back(_after_second_quad_depth{&sw, &se, d1});
          _stack.emplace_back(_call{ne_ptr});
        } else if (std::holds_alternative<_after_second_quad_depth>(_popped)) {
          auto [sw_ptr, se_ptr, d1] =
              std::move(std::get<_after_second_quad_depth>(_popped));
          _stack.pop_back();
          const quadtree &sw = *sw_ptr;
          const quadtree &se = *se_ptr;
          uint64_t d2 = _result;
          _stack.emplace_back(_after_third_quad_depth{&se, d1, d2});
          _stack.emplace_back(_call{sw_ptr});
        } else if (std::holds_alternative<_after_third_quad_depth>(_popped)) {
          auto [se_ptr, d1, d2] =
              std::move(std::get<_after_third_quad_depth>(_popped));
          _stack.pop_back();
          const quadtree &se = *se_ptr;
          uint64_t d3 = _result;
          _stack.emplace_back(_after_fourth_quad_depth{d1, d2, d3});
          _stack.emplace_back(_call{se_ptr});
        } else {
          auto [d1, d2, d3] =
              std::move(std::get<_after_fourth_quad_depth>(_popped));
          _stack.pop_back();
          _result = [&]() -> uint64_t {
            if ((d1 <= d2 ? d2 : d1) <= (d3 <= _result ? _result : d3)) {
              if (d3 <= _result) {
                return _result;
              }
              return d3;
            }
            if (d1 <= d2) {
              return d2;
            }
            return d1;
          }() + 1;
        }
      }
      return _result;
    }

    /// `quad_sum t` sums all values in quadtree.
    uint64_t quad_sum() const {
      const quadtree *_self = this;

      // Explicit stack for the non-tail recursion of quad_sum.
      struct _call {
        const quadtree *_self;
      };

      struct _after_first_quad_sum {
        const quadtree *ne;
        const quadtree *sw;
        const quadtree *se;
      };

      struct _after_second_quad_sum {
        const quadtree *sw;
        const quadtree *se;
        uint64_t quad_sum_result;
      };

      struct _after_third_quad_sum {
        const quadtree *se;
        uint64_t quad_sum_result_0;
        uint64_t quad_sum_result_1;
      };

      struct _after_fourth_quad_sum {
        uint64_t quad_sum_result_0;
        uint64_t quad_sum_result_1;
        uint64_t quad_sum_result_2;
      };

      using _frame =
          std::variant<_call, _after_first_quad_sum, _after_second_quad_sum,
                       _after_third_quad_sum, _after_fourth_quad_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<quadtree::QLeaf>(_sv.v())) {
            const auto &[x] = std::get<quadtree::QLeaf>(_sv.v());
            _result = std::move(x);
          } else {
            const auto &[nw, ne, sw, se] = std::get<quadtree::Quad>(_sv.v());
            _stack.emplace_back(
                _after_first_quad_sum{ne.get(), sw.get(), se.get()});
            _stack.emplace_back(_call{nw.get()});
          }
        } else if (std::holds_alternative<_after_first_quad_sum>(_popped)) {
          auto [ne_ptr, sw_ptr, se_ptr] =
              std::move(std::get<_after_first_quad_sum>(_popped));
          _stack.pop_back();
          const quadtree &ne = *ne_ptr;
          const quadtree &sw = *sw_ptr;
          const quadtree &se = *se_ptr;
          _stack.emplace_back(_after_second_quad_sum{&sw, &se, _result});
          _stack.emplace_back(_call{ne_ptr});
        } else if (std::holds_alternative<_after_second_quad_sum>(_popped)) {
          auto [sw_ptr, se_ptr, quad_sum_result] =
              std::move(std::get<_after_second_quad_sum>(_popped));
          _stack.pop_back();
          const quadtree &sw = *sw_ptr;
          const quadtree &se = *se_ptr;
          _stack.emplace_back(
              _after_third_quad_sum{&se, quad_sum_result, _result});
          _stack.emplace_back(_call{sw_ptr});
        } else if (std::holds_alternative<_after_third_quad_sum>(_popped)) {
          auto [se_ptr, quad_sum_result_0, quad_sum_result_1] =
              std::move(std::get<_after_third_quad_sum>(_popped));
          _stack.pop_back();
          const quadtree &se = *se_ptr;
          _stack.emplace_back(
              _after_fourth_quad_sum{quad_sum_result_0, quad_sum_result_1,
                                     _result});
          _stack.emplace_back(_call{se_ptr});
        } else {
          auto [quad_sum_result_0, quad_sum_result_1, quad_sum_result_2] =
              std::move(std::get<_after_fourth_quad_sum>(_popped));
          _stack.pop_back();
          _result = quad_sum_result_0 +
                    (quad_sum_result_1 + (quad_sum_result_2 + _result));
        }
      }
      return _result;
    }

    template <typename P, typename F0, typename F1>
    P quadtree_rec(F0 &&f, F1 &&f0) const {
      return this->template quadtree_rect<P>(f, f0);
    }

    template <typename P, typename F0, typename F1>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P quadtree_rect(F0 &&f, F1 &&f0) const {
      const quadtree *_self = this;

      // Explicit stack for the non-tail recursion of quadtree_rect.
      struct _call {
        const quadtree *_self;
      };

      struct _after_first_quadtree_rect {
        std::shared_ptr<quadtree> q0;
        const quadtree *q1;
        const quadtree *q2;
        const quadtree *q3;
      };

      struct _after_second_quadtree_rect {
        std::shared_ptr<quadtree> q0;
        const quadtree *q1;
        const quadtree *q2;
        const quadtree *q3;
        P quadtree_rect_result;
      };

      struct _after_third_quadtree_rect {
        std::shared_ptr<quadtree> q0;
        const quadtree *q1;
        const quadtree *q2;
        const quadtree *q3;
        P quadtree_rect_result_0;
        P quadtree_rect_result_1;
      };

      struct _after_fourth_quadtree_rect {
        std::shared_ptr<quadtree> q0;
        const quadtree *q1;
        const quadtree *q2;
        const quadtree *q3;
        P quadtree_rect_result_0;
        P quadtree_rect_result_1;
        P quadtree_rect_result_2;
      };

      using _frame = std::variant<
          _call, _after_first_quadtree_rect, _after_second_quadtree_rect,
          _after_third_quadtree_rect, _after_fourth_quadtree_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<quadtree::QLeaf>(_sv.v())) {
            const auto &[n] = std::get<quadtree::QLeaf>(_sv.v());
            _result = f(n);
          } else {
            const auto &[q0, q1, q2, q3] = std::get<quadtree::Quad>(_sv.v());
            _stack.emplace_back(
                _after_first_quadtree_rect{q0, q1.get(), q2.get(), q3.get()});
            _stack.emplace_back(_call{q0.get()});
          }
        } else if (std::holds_alternative<_after_first_quadtree_rect>(_popped)) {
          auto [q0, q1_ptr, q2_ptr, q3_ptr] =
              std::move(std::get<_after_first_quadtree_rect>(_popped));
          _stack.pop_back();
          const quadtree &q1 = *q1_ptr;
          const quadtree &q2 = *q2_ptr;
          const quadtree &q3 = *q3_ptr;
          _stack.emplace_back(_after_second_quadtree_rect{
              std::move(q0), &q1, &q2, &q3, std::move(_result)});
          _stack.emplace_back(_call{q1_ptr});
        } else if (std::holds_alternative<_after_second_quadtree_rect>(_popped)) {
          auto [q0, q1_ptr, q2_ptr, q3_ptr, quadtree_rect_result] =
              std::move(std::get<_after_second_quadtree_rect>(_popped));
          _stack.pop_back();
          const quadtree &q1 = *q1_ptr;
          const quadtree &q2 = *q2_ptr;
          const quadtree &q3 = *q3_ptr;
          _stack.emplace_back(_after_third_quadtree_rect{
              std::move(q0), &q1, &q2, &q3, std::move(quadtree_rect_result),
              std::move(_result)});
          _stack.emplace_back(_call{q2_ptr});
        } else if (std::holds_alternative<_after_third_quadtree_rect>(_popped)) {
          auto [q0, q1_ptr, q2_ptr, q3_ptr, quadtree_rect_result_0,
                quadtree_rect_result_1] =
              std::move(std::get<_after_third_quadtree_rect>(_popped));
          _stack.pop_back();
          const quadtree &q1 = *q1_ptr;
          const quadtree &q2 = *q2_ptr;
          const quadtree &q3 = *q3_ptr;
          _stack.emplace_back(_after_fourth_quadtree_rect{
              std::move(q0), &q1, &q2, &q3, std::move(quadtree_rect_result_0),
              std::move(quadtree_rect_result_1), std::move(_result)});
          _stack.emplace_back(_call{q3_ptr});
        } else {
          auto [q0, q1_ptr, q2_ptr, q3_ptr, quadtree_rect_result_0,
                quadtree_rect_result_1, quadtree_rect_result_2] =
              std::move(std::get<_after_fourth_quadtree_rect>(_popped));
          _stack.pop_back();
          const quadtree &q1 = *q1_ptr;
          const quadtree &q2 = *q2_ptr;
          const quadtree &q3 = *q3_ptr;
          _result =
              f0(*q0, std::move(quadtree_rect_result_0), q1,
                 std::move(quadtree_rect_result_1), q2,
                 std::move(quadtree_rect_result_2), q3, std::move(_result));
        }
      }
      return _result;
    }
  };

  /// `find_opt p l` finds first element satisfying predicate, returns option.
  template <typename F0>
  static std::optional<uint64_t> find_opt(F0 &&p, const List<uint64_t> &l) {
    // Tail recursion as a loop.
    const List<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
        return std::optional<uint64_t>();
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
        if (p(x)) {
          return std::make_optional<uint64_t>(x);
        }
        cur_l = xs.get();
      }
    }
  }

  /// `map_opt f l` maps option-returning function and filters out Nones.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename F0>
    requires std::is_invocable_r_v<std::optional<uint64_t>, F0 &,
                                   const uint64_t &>
  static List<uint64_t> map_opt(F0 &&f, const List<uint64_t> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<uint64_t>> _root{};
    std::shared_ptr<List<uint64_t>> *_write = nullptr;
    const List<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
        auto _value = List<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
        auto _cs = f(x);
        if (_cs.has_value()) {
          const uint64_t &y = *_cs;
          auto _cell = List<uint64_t>::Cons(y, nullptr);
          List<uint64_t> &_node =
              _write ? *(*_write =
                             std::make_shared<List<uint64_t>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
          cur_l = xs.get();
          continue;
        }
        cur_l = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  /// `filter_map p f l` filters and maps in one pass.
  template <typename F0, typename F1>
  static List<uint64_t> filter_map(F0 &&p, F1 &&f, const List<uint64_t> &l) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<uint64_t>> _root{};
    std::shared_ptr<List<uint64_t>> *_write = nullptr;
    const List<uint64_t> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
        auto _value = List<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
        if (p(x)) {
          auto _cell = List<uint64_t>::Cons(f(x), nullptr);
          List<uint64_t> &_node =
              _write ? *(*_write =
                             std::make_shared<List<uint64_t>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
          cur_l = xs.get();
          continue;
        }
        cur_l = xs.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  /// `find_first_some l` finds first Some value in list of options.
  static std::optional<uint64_t>
  find_first_some(const List<std::optional<uint64_t>> &l);

  /// Tree type with values in leaves.
  struct ltree {
    // TYPES
    struct LLeaf {
      uint64_t a0;
    };

    struct LNode {
      uint64_t a0;
      std::shared_ptr<ltree> a1;
      std::shared_ptr<ltree> a2;
    };

    using variant_t = std::variant<LLeaf, LNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ltree() {}

    explicit ltree(LLeaf _v) : v_(std::move(_v)) {}

    explicit ltree(LNode _v) : v_(std::move(_v)) {}

    static ltree lleaf(uint64_t a0) { return ltree(LLeaf{a0}); }

    static ltree lnode(uint64_t a0, crane::shared_child_slot<ltree> a1,
                       crane::shared_child_slot<ltree> a2) {
      return ltree(LNode{a0, a1.take(), a2.take()});
    }

    // MANIPULATORS
    ~ltree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<LLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<LNode>(&v_mut())) {
        if (!((_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<ltree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<LNode>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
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

    ltree(const ltree &) = default;
    ltree &operator=(const ltree &) = default;
    ltree(ltree &&) = default;
    ltree &operator=(ltree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// `ltree_max t1 t2` element-wise max of two leaf-trees.
    ltree ltree_max(const ltree &t2) const {
      const ltree *_self = this;

      // Explicit stack for the non-tail recursion of ltree_max.
      struct _call {
        const ltree *_self;
        const ltree *t2;
      };

      struct _after_first_ltree_max {
        const ltree *r1;
        const ltree *r2;
        uint64_t max_val;
      };

      struct _after_second_ltree_max {
        uint64_t max_val;
        ltree ltree_max_result;
      };

      using _frame =
          std::variant<_call, _after_first_ltree_max, _after_second_ltree_max>;
      ltree _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, &t2});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, t2_ptr] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const ltree &t2 = *t2_ptr;
          auto &&_sv = *_self;
          if (std::holds_alternative<ltree::LLeaf>(_sv.v())) {
            const auto &[x] = std::get<ltree::LLeaf>(_sv.v());
            if (std::holds_alternative<ltree::LLeaf>(t2.v())) {
              const auto &[y] = std::get<ltree::LLeaf>(t2.v());
              _result = ltree::lleaf(x <= y ? y : x);
            } else {
              _result = std::move(t2);
            }
          } else {
            const auto &[x, l1, r1] = std::get<ltree::LNode>(_sv.v());
            if (std::holds_alternative<ltree::LLeaf>(t2.v())) {
              _result = *_self;
            } else {
              const auto &[y, l2, r2] = std::get<ltree::LNode>(t2.v());
              uint64_t max_val;
              if (x <= y) {
                max_val = y;
              } else {
                max_val = x;
              }
              _stack.emplace_back(
                  _after_first_ltree_max{r1.get(), r2.get(), max_val});
              _stack.emplace_back(_call{l1.get(), l2.get()});
            }
          }
        } else if (std::holds_alternative<_after_first_ltree_max>(_popped)) {
          auto [r1_ptr, r2_ptr, max_val] =
              std::move(std::get<_after_first_ltree_max>(_popped));
          _stack.pop_back();
          const ltree &r1 = *r1_ptr;
          const ltree &r2 = *r2_ptr;
          _stack.emplace_back(
              _after_second_ltree_max{max_val, std::move(_result)});
          _stack.emplace_back(_call{r1_ptr, &r2});
        } else {
          auto [max_val, ltree_max_result] =
              std::move(std::get<_after_second_ltree_max>(_popped));
          _stack.pop_back();
          _result = ltree::lnode(max_val, std::move(ltree_max_result),
                                 std::move(_result));
        }
      }
      return _result;
    }

    template <typename P, typename F0, typename F1>
    P ltree_rec(F0 &&f, F1 &&f0) const {
      return this->template ltree_rect<P>(f, f0);
    }

    template <typename P, typename F0, typename F1>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P ltree_rect(F0 &&f, F1 &&f0) const {
      const ltree *_self = this;

      // Explicit stack for the non-tail recursion of ltree_rect.
      struct _call {
        const ltree *_self;
      };

      struct _after_first_ltree_rect {
        uint64_t n;
        std::shared_ptr<ltree> l0;
        const ltree *l1;
      };

      struct _after_second_ltree_rect {
        uint64_t n;
        std::shared_ptr<ltree> l0;
        const ltree *l1;
        P ltree_rect_result;
      };

      using _frame = std::variant<_call, _after_first_ltree_rect,
                                  _after_second_ltree_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<ltree::LLeaf>(_sv.v())) {
            const auto &[n] = std::get<ltree::LLeaf>(_sv.v());
            _result = f(n);
          } else {
            const auto &[n, l0, l1] = std::get<ltree::LNode>(_sv.v());
            _stack.emplace_back(_after_first_ltree_rect{n, l0, l1.get()});
            _stack.emplace_back(_call{l0.get()});
          }
        } else if (std::holds_alternative<_after_first_ltree_rect>(_popped)) {
          auto [n, l0, l1_ptr] =
              std::move(std::get<_after_first_ltree_rect>(_popped));
          _stack.pop_back();
          const ltree &l1 = *l1_ptr;
          _stack.emplace_back(_after_second_ltree_rect{n, std::move(l0), &l1,
                                                       std::move(_result)});
          _stack.emplace_back(_call{l1_ptr});
        } else {
          auto [n, l0, l1_ptr, ltree_rect_result] =
              std::move(std::get<_after_second_ltree_rect>(_popped));
          _stack.pop_back();
          const ltree &l1 = *l1_ptr;
          _result =
              f0(n, *l0, std::move(ltree_rect_result), l1, std::move(_result));
        }
      }
      return _result;
    }
  };
};
