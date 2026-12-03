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

    template <typename T1, typename F> T1 pbox_rec(F &&pBox) const {
      return this->template pbox_rect<T1>(pBox);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &>
    T1 pbox_rect(F &&pBox) const {
      const auto &[a] = *this;
      return pBox(a);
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

    template <typename T1, typename F> T1 ppair_rec(F &&pPair) const {
      return this->template ppair_rect<T1>(pPair);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &, const B &>
    T1 ppair_rect(F &&pPair) const {
      const auto &[a, b] = *this;
      return pPair(a, b);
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
      if (std::holds_alternative<PNothing>(this->v())) {
        return d;
      }
      const auto &[x] = std::get<PJust>(this->v());
      return x;
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &>
    pmaybe<T1> pmaybe_map(F &&f) const {
      if (std::holds_alternative<PNothing>(this->v())) {
        return pmaybe<T1>::pnothing();
      }
      const auto &[x] = std::get<PJust>(this->v());
      return pmaybe<T1>::pjust(f(x));
    }

    template <typename T1, typename F>
    T1 pmaybe_rec(T1 pNothing, F &&pJust) const {
      return this->template pmaybe_rect<T1>(std::move(pNothing), pJust);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &>
    T1 pmaybe_rect(T1 pNothing, F &&pJust) const {
      if (std::holds_alternative<PNothing>(this->v())) {
        return pNothing;
      }
      const auto &[a] = std::get<PJust>(this->v());
      return pJust(a);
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

      // _stack holds the calls still to run and the work left after each.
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
          if (std::holds_alternative<PLeaf>(_self->v())) {
            _result = 1;
          } else {
            const auto &[l, r] = std::get<PNode>(_self->v());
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

    template <typename T1, typename F, typename G>
    T1 ptree_rec(F &&pLeaf, G &&pNode) const {
      return this->template ptree_rect<T1>(pLeaf, pNode);
    }

    template <typename T1, typename F, typename G>
      requires std::is_invocable_r_v<T1, F &, const A &>
    T1 ptree_rect(F &&pLeaf, G &&pNode) const {
      const ptree<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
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
          if (std::holds_alternative<PLeaf>(_self->v())) {
            const auto &[a] = std::get<PLeaf>(_self->v());
            _result = pLeaf(a);
          } else {
            const auto &[p0, p1] = std::get<PNode>(_self->v());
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
          const ptree<A> &p1 = *std::get<_after_second_ptree_rect>(_popped).p1;
          auto [p0, _, ptree_rect_result] =
              std::move(std::get<_after_second_ptree_rect>(_popped));
          _stack.pop_back();
          _result =
              pNode(*p0, std::move(ptree_rect_result), p1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static inline const uint64_t test_pbox = pbox<uint64_t>::pbox0(42).punbox();
  static inline const uint64_t test_ppair_fst =
      ppair<uint64_t, bool>::ppair0(7, true).pfst();
  static inline const bool test_ppair_snd =
      ppair<uint64_t, bool>::ppair0(7, true).psnd();
  static inline const uint64_t test_pjust =
      pmaybe<uint64_t>::pjust(99).pmaybe_default(UINT64_C(0));
  static inline const uint64_t test_pnothing =
      pmaybe<uint64_t>::pnothing().pmaybe_default(UINT64_C(0));
  static inline const uint64_t test_pmap =
      pmaybe<uint64_t>::pjust(5).template pmaybe_map<uint64_t>(
          [](uint64_t x) { return x + 1; })
          .pmaybe_default(UINT64_C(0));
  static inline const uint64_t test_ptree = UINT64_C(1) + (UINT64_C(2) + 1) + 1;
};
