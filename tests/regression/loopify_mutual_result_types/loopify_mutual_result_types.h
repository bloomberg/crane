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

/// `dbl_e` and `dbl_md` are mutually recursive and return different types (`e`
/// and `md`). With `Set Crane Loopify`, `dbl_e` becomes a frame-stack loop that
/// inlines `dbl_md` as extra frames (`_Enter_inl`), but both halves store into
/// the one `_result` variable, declared at `dbl_e`'s result type:
/// `_result = Md::mnull();` assigns an `md` to an `e` -- "no viable overloaded
/// '='" -- and the resume frame then hands that `_result` to a constructor
/// expecting the other type.
///
/// Found in Vellvm with the global `Set Crane Loopify`: `Traversal.ft_exp` /
/// `ft_metadata`, 4 of its 59 errors.
struct LoopifyMutualResultTypes {
  struct e;
  struct md;

  struct e {
    // TYPES
    struct Leaf {
      uint64_t n;
    };

    struct Add {
      std::shared_ptr<e> a;
      std::shared_ptr<e> b;
    };

    struct Meta {
      std::shared_ptr<md> m;
    };

    using variant_t = std::variant<Leaf, Add, Meta>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    e() {}

    explicit e(Leaf _v) : v_(std::move(_v)) {}

    explicit e(Add _v) : v_(std::move(_v)) {}

    explicit e(Meta _v) : v_(std::move(_v)) {}

    static e leaf(uint64_t n) { return e(Leaf{n}); }

    static e add(crane::shared_child_slot<e> a, crane::shared_child_slot<e> b) {
      return e(Add{a.take(), b.take()});
    }

    static e meta(md m) { return e(Meta{std::make_shared<md>(std::move(m))}); }

    // MANIPULATORS
    ~e() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Add>(&_v)) {
          if (_alt->a && _alt->a.use_count() == 1) {
            _stack.push_back(std::move(_alt->a));
          }
          if (_alt->b && _alt->b.use_count() == 1) {
            _stack.push_back(std::move(_alt->b));
          }
        }
        if (auto *_alt = std::get_if<Meta>(&_v)) {
          if (_alt->m && _alt->m.use_count() == 1) {
            _stack.push_back(std::move(_alt->m));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<e>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<md>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<md::MConst>(&_pv)) {
                if (_alt->x && _alt->x.use_count() == 1) {
                  _stack.push_back(std::move(_alt->x));
                }
              }
              if (auto *_alt = std::get_if<md::MPair>(&_pv)) {
                if (_alt->a && _alt->a.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a));
                }
                if (_alt->b && _alt->b.use_count() == 1) {
                  _stack.push_back(std::move(_alt->b));
                }
              }
            }
          }
        }
      }
    }

    e(const e &) = default;
    e &operator=(const e &) = default;
    e(e &&) = default;
    e &operator=(e &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct md {
    // TYPES
    struct MNull {};

    struct MConst {
      std::shared_ptr<e> x;
    };

    struct MPair {
      std::shared_ptr<md> a;
      std::shared_ptr<md> b;
    };

    using variant_t = std::variant<MNull, MConst, MPair>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    md() {}

    explicit md(MNull _v) : v_(_v) {}

    explicit md(MConst _v) : v_(std::move(_v)) {}

    explicit md(MPair _v) : v_(std::move(_v)) {}

    static md mnull() { return md(MNull{}); }

    static md mconst(e x) {
      return md(MConst{std::make_shared<e>(std::move(x))});
    }

    static md mpair(crane::shared_child_slot<md> a,
                    crane::shared_child_slot<md> b) {
      return md(MPair{a.take(), b.take()});
    }

    // MANIPULATORS
    ~md() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<MConst>(&_v)) {
          if (_alt->x && _alt->x.use_count() == 1) {
            _stack.push_back(std::move(_alt->x));
          }
        }
        if (auto *_alt = std::get_if<MPair>(&_v)) {
          if (_alt->a && _alt->a.use_count() == 1) {
            _stack.push_back(std::move(_alt->a));
          }
          if (_alt->b && _alt->b.use_count() == 1) {
            _stack.push_back(std::move(_alt->b));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<md>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<e>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<e::Add>(&_pv)) {
                if (_alt->a && _alt->a.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a));
                }
                if (_alt->b && _alt->b.use_count() == 1) {
                  _stack.push_back(std::move(_alt->b));
                }
              }
              if (auto *_alt = std::get_if<e::Meta>(&_pv)) {
                if (_alt->m && _alt->m.use_count() == 1) {
                  _stack.push_back(std::move(_alt->m));
                }
              }
            }
          }
        }
      }
    }

    md(const md &) = default;
    md &operator=(const md &) = default;
    md(md &&) = default;
    md &operator=(md &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G, typename H>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P e_rect(F &&leaf, G &&add, H &&meta, const e &e0) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const e *e0;
    };

    struct _after_first_e_rect {
      std::shared_ptr<e> a;
      const e *b;
    };

    struct _after_second_e_rect {
      std::shared_ptr<e> a;
      const e *b;
      P e_rect_result;
    };

    using _frame =
        std::variant<_call, _after_first_e_rect, _after_second_e_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&e0});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const e &e0 = *std::get<_call>(_popped).e0;
        _stack.pop_back();
        if (std::holds_alternative<e::Leaf>(e0.v())) {
          const auto &[n] = std::get<e::Leaf>(e0.v());
          _result = leaf(n);
        } else if (std::holds_alternative<e::Add>(e0.v())) {
          const auto &[a, b] = std::get<e::Add>(e0.v());
          _stack.emplace_back(_after_first_e_rect{a, b.get()});
          _stack.emplace_back(_call{a.get()});
        } else {
          const auto &[m] = std::get<e::Meta>(e0.v());
          _result = meta(*m);
        }
      } else if (std::holds_alternative<_after_first_e_rect>(_popped)) {
        const e &b = *std::get<_after_first_e_rect>(_popped).b;
        auto [a, _] = std::move(std::get<_after_first_e_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_e_rect{std::move(a), &b, std::move(_result)});
        _stack.emplace_back(_call{&b});
      } else {
        const e &b = *std::get<_after_second_e_rect>(_popped).b;
        auto [a, _, e_rect_result] =
            std::move(std::get<_after_second_e_rect>(_popped));
        _stack.pop_back();
        _result = add(*a, std::move(e_rect_result), b, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G, typename H>
  static P e_rec(F &&leaf, G &&add, H &&meta, const e &e0) {
    return e_rect<P>(leaf, add, meta, e0);
  }

  template <typename P, typename F, typename G>
  static P md_rect(P mNull, F &&mConst, G &&mPair, const md &m) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const md *m;
    };

    struct _after_first_md_rect {
      std::shared_ptr<md> a;
      const md *b;
    };

    struct _after_second_md_rect {
      std::shared_ptr<md> a;
      const md *b;
      P md_rect_result;
    };

    using _frame =
        std::variant<_call, _after_first_md_rect, _after_second_md_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const md &m = *std::get<_call>(_popped).m;
        _stack.pop_back();
        if (std::holds_alternative<md::MNull>(m.v())) {
          _result = mNull;
        } else if (std::holds_alternative<md::MConst>(m.v())) {
          const auto &[x] = std::get<md::MConst>(m.v());
          _result = mConst(*x);
        } else {
          const auto &[a, b] = std::get<md::MPair>(m.v());
          _stack.emplace_back(_after_first_md_rect{a, b.get()});
          _stack.emplace_back(_call{a.get()});
        }
      } else if (std::holds_alternative<_after_first_md_rect>(_popped)) {
        const md &b = *std::get<_after_first_md_rect>(_popped).b;
        auto [a, _] = std::move(std::get<_after_first_md_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_md_rect{std::move(a), &b, std::move(_result)});
        _stack.emplace_back(_call{&b});
      } else {
        const md &b = *std::get<_after_second_md_rect>(_popped).b;
        auto [a, _, md_rect_result] =
            std::move(std::get<_after_second_md_rect>(_popped));
        _stack.pop_back();
        _result = mPair(*a, std::move(md_rect_result), b, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G>
  static P md_rec(P mNull, F &&mConst, G &&mPair, const md &m) {
    return md_rect<P>(std::move(mNull), mConst, mPair, m);
  }

  static e dbl_e(const e &x);
  static md dbl_md(const md &m);
  static uint64_t sum_e(const e &x);
  static uint64_t sum_md(const md &m);
  [[gnu::used]] static inline const e sample = e::add(
      e::leaf(1),
      e::meta(md::mpair(md::mconst(e::add(e::leaf(2), e::leaf(3))),
                        md::mpair(md::mnull(), md::mconst(e::leaf(4))))));
  /// 2 * (1 + 2 + 3 + 4).
  static bool check();
};
