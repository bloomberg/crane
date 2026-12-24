#pragma once
/// @file
/// Loopify's limit on continuation-passing recursion (the shape of qedb's
/// `compile_collection`, `Backend/Collection.v`): `go` calls itself inside the
/// consumers it builds and passes down, so the call runs whenever a consumer is
/// invoked, not where `go` could push a frame. Loopify does not cover such
/// calls (docs/Reference-Manual.md, `Set Crane Loopify`): under
/// `Set Crane Loopify Strict` the extraction is an error, and without `Strict`
/// `go` stays recursive and computes `m = Some 3`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct Nat {
  static bool even(uint64_t n);
};

struct LoopifyCpsConsumer {
  struct query {
    // TYPES
    struct Leaf {
      uint64_t a0;
    };

    struct Prod {
      std::shared_ptr<query> a0;
      std::shared_ptr<query> a1;
    };

    struct Even {
      std::shared_ptr<query> a0;
    };

    using variant_t = std::variant<Leaf, Prod, Even>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    query() {}

    explicit query(Leaf _v) : v_(std::move(_v)) {}

    explicit query(Prod _v) : v_(std::move(_v)) {}

    explicit query(Even _v) : v_(std::move(_v)) {}

    static query leaf(uint64_t a0) { return query(Leaf{a0}); }

    static query prod(crane::shared_child_slot<query> a0,
                      crane::shared_child_slot<query> a1) {
      return query(Prod{a0.take(), a1.take()});
    }

    static query even(crane::shared_child_slot<query> a0) {
      return query(Even{a0.take()});
    }

    // MANIPULATORS
    ~query() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Prod>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<Even>(&v_mut())) {
        if (!(_alt->a0 && _alt->a0.use_count() == 1)) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<query>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Prod>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<Even>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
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

    query(const query &) = default;
    query &operator=(const query &) = default;
    query(query &&) = default;
    query &operator=(query &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G, typename H>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P query_rect(F &&leaf, G &&prod, H &&even0, const query &q) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const query *q;
    };

    struct _after_first_query_rect {
      std::shared_ptr<query> q0;
      const query *q1;
    };

    struct _after_second_query_rect {
      std::shared_ptr<query> q0;
      const query *q1;
      P query_rect_result;
    };

    struct _after_query_rect {
      std::shared_ptr<query> q0;
    };

    using _frame = std::variant<_call, _after_first_query_rect,
                                _after_second_query_rect, _after_query_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&q});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const query &q = *std::get<_call>(_popped).q;
        _stack.pop_back();
        if (std::holds_alternative<query::Leaf>(q.v())) {
          const auto &[n] = std::get<query::Leaf>(q.v());
          _result = leaf(n);
        } else if (std::holds_alternative<query::Prod>(q.v())) {
          const auto &[q0, q1] = std::get<query::Prod>(q.v());
          _stack.emplace_back(_after_first_query_rect{q0, q1.get()});
          _stack.emplace_back(_call{q0.get()});
        } else {
          const auto &[q0] = std::get<query::Even>(q.v());
          _stack.emplace_back(_after_query_rect{q0});
          _stack.emplace_back(_call{q0.get()});
        }
      } else if (std::holds_alternative<_after_first_query_rect>(_popped)) {
        const query &q1 = *std::get<_after_first_query_rect>(_popped).q1;
        auto [q0, _] = std::move(std::get<_after_first_query_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_query_rect{std::move(q0), &q1, std::move(_result)});
        _stack.emplace_back(_call{&q1});
      } else if (std::holds_alternative<_after_second_query_rect>(_popped)) {
        const query &q1 = *std::get<_after_second_query_rect>(_popped).q1;
        auto [q0, _, query_rect_result] =
            std::move(std::get<_after_second_query_rect>(_popped));
        _stack.pop_back();
        _result =
            prod(*q0, std::move(query_rect_result), q1, std::move(_result));
      } else {
        auto [q0] = std::move(std::get<_after_query_rect>(_popped));
        _stack.pop_back();
        _result = even0(*q0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G, typename H>
  static P query_rec(F &&leaf, G &&prod, H &&even0, const query &q) {
    return query_rect<P>(leaf, prod, even0, q);
  }

  using consumer = crane::fn<std::optional<uint64_t>(uint64_t, uint64_t)>;
  static std::optional<uint64_t> go(const query &q, const consumer &k,
                                    uint64_t b);
  static inline const std::optional<uint64_t> m = go(
      query::prod(query::leaf(1), query::even(query::leaf(2))),
      [](uint64_t a, uint64_t b) {
        return std::make_optional<uint64_t>(a + b);
      },
      0);
};
