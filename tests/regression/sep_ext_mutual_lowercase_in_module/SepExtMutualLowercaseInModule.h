#pragma once
/// @file
/// Under Crane Separate Extraction, a mutual inductive with lowercase names
/// declared inside a Module did not compile. The forward declarations were
/// printed under the Rocq names (`struct mterm; struct mlist;`) while the
/// definitions and every reference capitalise them (`struct Mterm`,
/// `std::shared_ptr<Mlist>`). A forward declaration is now named as the
/// struct's definition is. Found by cranefuzz (round 46, FZ_SEP mode: every
/// generated case failed on its prelude's mterm/mlist). Expected: compiles;
/// `r = 6`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <type_traits>
#include <utility>
#include <variant>

namespace SepExtMutualLowercaseInModule {
struct SepMutual {
  struct Mterm;
  struct Mlist;

  struct Mterm {
    // TYPES
    struct MLit {
      uint64_t a0;
    };

    struct MAdd {
      std::shared_ptr<Mterm> a0;
      std::shared_ptr<Mlist> a1;
    };

    using variant_t = std::variant<MLit, MAdd>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    Mterm() {}

    explicit Mterm(MLit _v) : v_(std::move(_v)) {}

    explicit Mterm(MAdd _v) : v_(std::move(_v)) {}

    static Mterm mlit(uint64_t a0) { return Mterm(MLit{a0}); }

    static Mterm madd(crane::shared_child_slot<Mterm> a0, Mlist a1) {
      return Mterm(MAdd{a0.take(), std::make_shared<Mlist>(std::move(a1))});
    }

    // MANIPULATORS
    ~Mterm() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<MAdd>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<Mterm>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<Mlist>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<Mlist::MCons>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
              }
            }
          }
        }
      }
    }

    Mterm(const Mterm &) = default;
    Mterm &operator=(const Mterm &) = default;
    Mterm(Mterm &&) = default;
    Mterm &operator=(Mterm &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct Mlist {
    // TYPES
    struct MNil {};

    struct MCons {
      std::shared_ptr<Mterm> a0;
      std::shared_ptr<Mlist> a1;
    };

    using variant_t = std::variant<MNil, MCons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    Mlist() {}

    explicit Mlist(MNil _v) : v_(_v) {}

    explicit Mlist(MCons _v) : v_(std::move(_v)) {}

    static Mlist mnil() { return Mlist(MNil{}); }

    static Mlist mcons(Mterm a0, crane::shared_child_slot<Mlist> a1) {
      return Mlist(MCons{std::make_shared<Mterm>(std::move(a0)), a1.take()});
    }

    static Mlist of(std::initializer_list<Mterm> xs) {
      Mlist l = Mlist::mnil();
      for (auto &x : std::views::reverse(xs)) {
        l = Mlist::mcons(x, std::move(l));
      }
      return l;
    }

    // MANIPULATORS
    ~Mlist() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<MCons>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<Mlist>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<Mterm>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<Mterm::MAdd>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
              }
            }
          }
        }
      }
    }

    Mlist(const Mlist &) = default;
    Mlist &operator=(const Mlist &) = default;
    Mlist(Mlist &&) = default;
    Mlist &operator=(Mlist &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P mterm_rect(F &&mLit, G &&mAdd, const Mterm &m) {
    if (std::holds_alternative<Mterm::MLit>(m.v())) {
      const auto &[n] = std::get<Mterm::MLit>(m.v());
      return mLit(n);
    } else {
      const auto &[m0, m1] = std::get<Mterm::MAdd>(m.v());
      return mAdd(*m0, mterm_rect<P>(mLit, mAdd, *m0), *m1);
    }
  }

  template <typename P, typename F, typename G>
  static P mterm_rec(F &&mLit, G &&mAdd, const Mterm &m) {
    return mterm_rect<P>(mLit, mAdd, m);
  }

  template <typename P, typename F>
  static P mlist_rect(P mNil, F &&mCons, const Mlist &m) {
    if (std::holds_alternative<Mlist::MNil>(m.v())) {
      return mNil;
    }
    const auto &[m0, m1] = std::get<Mlist::MCons>(m.v());
    return mCons(*m0, *m1, mlist_rect<P>(std::move(mNil), mCons, *m1));
  }

  template <typename P, typename F>
  static P mlist_rec(P mNil, F &&mCons, const Mlist &m) {
    return mlist_rect<P>(std::move(mNil), mCons, m);
  }

  static uint64_t mt_obs(const Mterm &t);
  static uint64_t ml_obs(const Mlist &l);

  static const uint64_t &r() {
    static const uint64_t v = mt_obs(Mterm::madd(
        Mterm::mlit(2), Mlist::mcons(Mterm::mlit(3), Mlist::mnil())));
    return v;
  }
};
} // namespace SepExtMutualLowercaseInModule
