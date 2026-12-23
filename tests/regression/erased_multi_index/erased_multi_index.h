#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

/// Memory safety probe: type-indexed inductives with multiple indices.
///
/// Tests code generation for inductives indexed by multiple types. These should
/// all be erased to std::any, and any_cast must use the correct type.
struct ErasedMultiIndex {
  /// Two type indices — both erased.
  struct tagged {
    // DATA
    crane::obj a0;
    crane::obj a1;

    // ACCESSORS
    tagged clone() const { return {a0, a1}; }

    // CREATORS
    static tagged mktagged(crane::obj a0, crane::obj a1) {
      return {std::move(a0), std::move(a1)};
    }

    template <typename V> V get_val() const {
      const auto &[_, v] = *this;
      return crane_any_cast<V>(v);
    }

    template <typename K> K get_key() const {
      const auto &[k, _] = *this;
      return crane_any_cast<K>(k);
    }

    template <typename P, typename S, typename S0, typename F>
    P tagged_rec(F &&mkTagged) const {
      return this->template tagged_rect<P, S, S0>(mkTagged);
    }

    template <typename P, typename S, typename S0, typename F>
    P tagged_rect(F &&mkTagged) const {
      const auto &[k, v] = *this;
      return crane_any_cast<P>(crane_call_erased(mkTagged, crane_any_cast<S>(k),
                                                 crane_any_cast<S0>(v)));
    }
  };

  static inline const uint64_t test_tagged = []() {
    tagged t = tagged::mktagged(UINT64_C(42), true);
    return t.template get_key<uint64_t>();
  }();

  /// Heterogeneous list using type-indexed existential.
  struct hlist {
    // TYPES
    struct HNil {};

    struct HCons {
      crane::obj a0;
      std::shared_ptr<hlist> a1;
    };

    using variant_t = std::variant<HNil, HCons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    hlist() {}

    explicit hlist(HNil _v) : v_(_v) {}

    explicit hlist(HCons _v) : v_(std::move(_v)) {}

    static hlist hnil() { return hlist(HNil{}); }

    static hlist hcons(crane::obj a0, crane::shared_child_slot<hlist> a1) {
      return hlist(HCons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~hlist() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<hlist> {
        if (auto *_alt = std::get_if<HCons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<hlist> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    hlist(const hlist &) = default;
    hlist &operator=(const hlist &) = default;
    hlist(hlist &&) = default;
    hlist &operator=(hlist &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t hlist_length() const {
      std::size_t _pending = 0;
      const hlist *cur = this;
      while (const auto *h = std::get_if<HCons>(&cur->v())) {
        const auto &[_, rest] = *h;
        ++_pending;
        cur = rest.get();
      }
      return _pending;
    }

    template <typename P, typename F> P hlist_rec(P hNil, F &&hCons) const {
      return this->template hlist_rect<P>(std::move(hNil), hCons);
    }

    template <typename P, typename F> P hlist_rect(P hNil, F &&hCons) const {
      const hlist *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const hlist *_self;
      };

      struct _after_hlist_rect {
        crane::obj a;
        std::shared_ptr<hlist> h0;
      };

      using _frame = std::variant<_call, _after_hlist_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<HNil>(_self->v())) {
            _result = hNil;
          } else {
            const auto &[a, h0] = std::get<HCons>(_self->v());
            _stack.emplace_back(_after_hlist_rect{a, h0});
            _stack.emplace_back(_call{h0.get()});
          }
        } else {
          auto [a, h0] = std::move(std::get<_after_hlist_rect>(_popped));
          _stack.pop_back();
          _result = crane_any_cast<P>(hCons(a, *h0, std::move(_result)));
        }
      }
      return _result;
    }
  };

  static inline const uint64_t test_hlist = []() {
    hlist l = hlist::hcons(
        UINT64_C(42),
        hlist::hcons(true, hlist::hcons(UINT64_C(7), hlist::hnil())));
    return l.hlist_length();
  }();
};
