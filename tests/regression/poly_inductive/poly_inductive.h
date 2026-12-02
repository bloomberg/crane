#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct PolyInductive {
  template <typename A> struct pbox {
    // DATA
    A a0;

    // ACCESSORS
    pbox<A> clone() const { return {a0}; }

    // CREATORS
    static pbox<A> pbox0(A a0) { return {std::move(a0)}; }

    A punbox() const {
      const auto &[x] = *this;
      return x;
    }

    template <typename T1, typename F0> T1 pbox_rec(F0 &&f) const {
      return this->template pbox_rect<T1>(f);
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, const A &>
    T1 pbox_rect(F0 &&f) const {
      const auto &[a] = *this;
      return f(a);
    }
  };

  template <typename A, typename B> struct ppair {
    // DATA
    A a0;
    B a1;

    // ACCESSORS
    ppair<A, B> clone() const { return {a0, a1}; }

    // CREATORS
    static ppair<A, B> ppair0(A a0, B a1) {
      return {std::move(a0), std::move(a1)};
    }

    B psnd() const {
      const auto &[_, b] = *this;
      return b;
    }

    A pfst() const {
      const auto &[a, _] = *this;
      return a;
    }

    template <typename T1, typename F0> T1 ppair_rec(F0 &&f) const {
      return this->template ppair_rect<T1>(f);
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, const A &, const B &>
    T1 ppair_rect(F0 &&f) const {
      const auto &[a, b] = *this;
      return f(a, b);
    }
  };

  template <typename A> struct pmaybe {
    // TYPES
    struct PNothing {};

    struct PJust {
      A a0;
    };

    using variant_t = std::variant<PNothing, PJust>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    pmaybe() {}

    explicit pmaybe(PNothing _v) : v_(_v) {}

    explicit pmaybe(PJust _v) : v_(std::move(_v)) {}

    static pmaybe<A> pnothing() { return pmaybe<A>(PNothing{}); }

    static pmaybe<A> pjust(A a0) { return pmaybe<A>(PJust{std::move(a0)}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    A pmaybe_default(A d) const {
      if (std::holds_alternative<typename pmaybe<A>::PNothing>(this->v())) {
        return d;
      } else {
        const auto &[x] = std::get<typename pmaybe<A>::PJust>(this->v());
        return x;
      }
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, const A &>
    pmaybe<T1> pmaybe_map(F0 &&f) const {
      if (std::holds_alternative<typename pmaybe<A>::PNothing>(this->v())) {
        return pmaybe<T1>::pnothing();
      } else {
        const auto &[x] = std::get<typename pmaybe<A>::PJust>(this->v());
        return pmaybe<T1>::pjust(f(x));
      }
    }

    template <typename T1, typename F1> T1 pmaybe_rec(T1 f, F1 &&f0) const {
      return this->template pmaybe_rect<T1>(std::move(f), f0);
    }

    template <typename T1, typename F1>
      requires std::is_invocable_r_v<T1, F1 &, const A &>
    T1 pmaybe_rect(T1 f, F1 &&f0) const {
      if (std::holds_alternative<typename pmaybe<A>::PNothing>(this->v())) {
        return f;
      } else {
        const auto &[a] = std::get<typename pmaybe<A>::PJust>(this->v());
        return f0(a);
      }
    }
  };

  template <typename A> struct ptree {
    // TYPES
    struct PLeaf {
      A a0;
    };

    struct PNode {
      std::shared_ptr<ptree<A>> a0;
      std::shared_ptr<ptree<A>> a1;
    };

    using variant_t = std::variant<PLeaf, PNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ptree() {}

    explicit ptree(PLeaf _v) : v_(std::move(_v)) {}

    explicit ptree(PNode _v) : v_(std::move(_v)) {}

    static ptree<A> pleaf(A a0) { return ptree<A>(PLeaf{std::move(a0)}); }

    static ptree<A> pnode(crane::shared_child_slot<ptree<A>> a0,
                          crane::shared_child_slot<ptree<A>> a1) {
      return ptree<A>(PNode{a0.take(), a1.take()});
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
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<ptree<A>>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<PNode>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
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

    uint64_t ptree_size() const {
      const ptree<A> *_self = this;

      // Explicit stack for the non-tail recursion of ptree_size.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_first_ptree_size {
        const ptree<A> *r;
      };

      struct _after_second_ptree_size {
        uint64_t ptree_size_result;
      };

      using _frame = std::variant<_call, _after_first_ptree_size,
                                  _after_second_ptree_size>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<typename ptree<A>::PLeaf>(_sv.v())) {
            _result = 1;
          } else {
            const auto &[l, r] = std::get<typename ptree<A>::PNode>(_sv.v());
            _stack.emplace_back(_after_first_ptree_size{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_ptree_size>(_popped)) {
          auto [r_ptr] = std::move(std::get<_after_first_ptree_size>(_popped));
          _stack.pop_back();
          const ptree<A> &r = *r_ptr;
          _stack.emplace_back(_after_second_ptree_size{_result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [ptree_size_result] =
              std::move(std::get<_after_second_ptree_size>(_popped));
          _stack.pop_back();
          _result = ptree_size_result + _result + 1;
        }
      }
      return _result;
    }

    template <typename T1, typename F0, typename F1>
    T1 ptree_rec(F0 &&f, F1 &&f0) const {
      return this->template ptree_rect<T1>(f, f0);
    }

    template <typename T1, typename F0, typename F1>
      requires std::is_invocable_r_v<T1, F0 &, const A &>
    T1 ptree_rect(F0 &&f, F1 &&f0) const {
      const ptree<A> *_self = this;

      // Explicit stack for the non-tail recursion of ptree_rect.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_first_ptree_rect {
        std::shared_ptr<ptree<A>> p0;
        const ptree<A> *p1;
      };

      struct _after_second_ptree_rect {
        std::shared_ptr<ptree<A>> p0;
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
            const auto &[y] = std::get<typename ptree<A>::PLeaf>(_sv.v());
            _result = f(y);
          } else {
            const auto &[p0, p1] = std::get<typename ptree<A>::PNode>(_sv.v());
            _stack.emplace_back(_after_first_ptree_rect{p0, p1.get()});
            _stack.emplace_back(_call{p0.get()});
          }
        } else if (std::holds_alternative<_after_first_ptree_rect>(_popped)) {
          auto [p0, p1_ptr] =
              std::move(std::get<_after_first_ptree_rect>(_popped));
          _stack.pop_back();
          const ptree<A> &p1 = *p1_ptr;
          _stack.emplace_back(
              _after_second_ptree_rect{std::move(p0), &p1, std::move(_result)});
          _stack.emplace_back(_call{p1_ptr});
        } else {
          auto [p0, p1_ptr, ptree_rect_result] =
              std::move(std::get<_after_second_ptree_rect>(_popped));
          _stack.pop_back();
          const ptree<A> &p1 = *p1_ptr;
          _result =
              f0(*p0, std::move(ptree_rect_result), p1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static inline const uint64_t test_pbox =
      pbox<uint64_t>::pbox0(UINT64_C(42)).punbox();
  static inline const uint64_t test_ppair_fst =
      ppair<uint64_t, bool>::ppair0(UINT64_C(7), true).pfst();
  static inline const bool test_ppair_snd =
      ppair<uint64_t, bool>::ppair0(UINT64_C(7), true).psnd();
  static inline const uint64_t test_pjust =
      pmaybe<uint64_t>::pjust(UINT64_C(99)).pmaybe_default(UINT64_C(0));
  static inline const uint64_t test_pnothing =
      pmaybe<uint64_t>::pnothing().pmaybe_default(UINT64_C(0));
  static inline const uint64_t test_pmap =
      pmaybe<uint64_t>::pjust(UINT64_C(5)).template pmaybe_map<uint64_t>(
          [](uint64_t x) { return x + 1; })
          .pmaybe_default(UINT64_C(0));
  static inline const uint64_t test_ptree =
      ptree<uint64_t>::pnode(
          ptree<uint64_t>::pleaf(UINT64_C(1)),
          ptree<uint64_t>::pnode(ptree<uint64_t>::pleaf(UINT64_C(2)),
                                 ptree<uint64_t>::pleaf(UINT64_C(3))))
          .ptree_size();
};
