#pragma once
/// @file
/// Regression: under `Set Crane Loopify` and `Set Crane SharedVariant`, a
/// recursive function whose recursive call sits in a constructor field (tail
/// modulo cons) and whose other field is a closed constructor term
/// (`MCons (MLit 0) (MCons (MLit 0) MNil)`). The closed term is hoisted to a
/// `static const` ({!Cpp_passes.Constants}), and the loop allocates the cell
/// holding it. The constant must say the type it builds, so the cell is the
/// shared variant's own `shared_box<mlist>::make` rather than `make_shared` at
/// `decltype` of the marker; and a `decltype` that does hold a constant reads
/// its initialiser, never the undefined marker `crane::constant`. Found by
/// cranefuzz (round 49, FZ_FUN_POLY=0 mode, seed 49012). Expected: compiles;
/// `t = 1`.

#include "crane_variant.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <cstdint>
#include <optional>
#include <type_traits>
#include <utility>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    crane::shared_box<List<A>> l;
  };

  using variant_t = crane::shared_variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, List<A> l) {
    return List<A>(
        Cons{std::move(a), crane::shared_box<List<A>>::make(std::move(l))});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct TmcHoistedConstantDecltype {
  struct mterm;
  struct mlist;

  struct mterm {
    // TYPES
    struct MLit {
      uint64_t a0;
    };

    struct MAdd {
      crane::shared_box<mterm> a0;
      crane::shared_box<mlist> a1;
    };

    using variant_t = crane::shared_variant<MLit, MAdd>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mterm() {}

    explicit mterm(MLit _v) : v_(std::move(_v)) {}

    explicit mterm(MAdd _v) : v_(std::move(_v)) {}

    static mterm mlit(uint64_t a0) { return mterm(MLit{a0}); }

    static mterm madd(mterm a0, mlist a1) {
      return mterm(MAdd{crane::shared_box<mterm>::make(std::move(a0)),
                        crane::shared_box<mlist>::make(std::move(a1))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct mlist {
    // TYPES
    struct MNil {};

    struct MCons {
      crane::shared_box<mterm> a0;
      crane::shared_box<mlist> a1;
    };

    using variant_t = crane::shared_variant<MNil, MCons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mlist() {}

    explicit mlist(MNil _v) : v_(_v) {}

    explicit mlist(MCons _v) : v_(std::move(_v)) {}

    static mlist mnil() { return mlist(MNil{}); }

    static mlist mcons(mterm a0, mlist a1) {
      return mlist(MCons{crane::shared_box<mterm>::make(std::move(a0)),
                         crane::shared_box<mlist>::make(std::move(a1))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P mterm_rect(F &&mLit, G &&mAdd, const mterm &m) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const mterm *m;
    };

    struct _after_mterm_rect {
      crane::shared_box<mterm> m0;
      crane::shared_box<mlist> m1;
    };

    using _frame = std::variant<_call, _after_mterm_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (crane::holds_alternative<_call>(_popped)) {
        const mterm &m = *crane::get<_call>(_popped).m;
        _stack.pop_back();
        if (crane::holds_alternative<mterm::MLit>(m.v())) {
          const auto &[n] = crane::get<mterm::MLit>(m.v());
          _result = mLit(n);
        } else {
          const auto &[m0, m1] = crane::get<mterm::MAdd>(m.v());
          _stack.emplace_back(_after_mterm_rect{m0, m1});
          _stack.emplace_back(_call{m0.get()});
        }
      } else {
        auto [m0, m1] = std::move(crane::get<_after_mterm_rect>(_popped));
        _stack.pop_back();
        _result = mAdd(*m0, std::move(_result), *m1);
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G>
  static P mterm_rec(F &&mLit, G &&mAdd, const mterm &m) {
    return mterm_rect<P>(mLit, mAdd, m);
  }

  template <typename P, typename F>
  static P mlist_rect(P mNil, F &&mCons, const mlist &m) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const mlist *m;
    };

    struct _after_mlist_rect {
      crane::shared_box<mterm> m0;
      crane::shared_box<mlist> m1;
    };

    using _frame = std::variant<_call, _after_mlist_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (crane::holds_alternative<_call>(_popped)) {
        const mlist &m = *crane::get<_call>(_popped).m;
        _stack.pop_back();
        if (crane::holds_alternative<mlist::MNil>(m.v())) {
          _result = mNil;
        } else {
          const auto &[m0, m1] = crane::get<mlist::MCons>(m.v());
          _stack.emplace_back(_after_mlist_rect{m0, m1});
          _stack.emplace_back(_call{m1.get()});
        }
      } else {
        auto [m0, m1] = std::move(crane::get<_after_mlist_rect>(_popped));
        _stack.pop_back();
        _result = mCons(*m0, *m1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F>
  static P mlist_rec(P mNil, F &&mCons, const mlist &m) {
    return mlist_rect<P>(std::move(mNil), mCons, m);
  }

  static mterm g(const List<bool> &l);
  static inline const uint64_t t = []() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto k = crane::immortal(
        List<bool>::cons(true, List<bool>::cons(false, List<bool>::nil())));
    auto &&_sv = g(k);
    if (crane::holds_alternative<mterm::MLit>(_sv.v())) {
      return UINT64_C(0);
    } else {
      return UINT64_C(1);
    }
  }();
};
