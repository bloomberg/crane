#pragma once
/// @file
/// Crane bug, found by Ephyra round 31: `id f x` (with `id` declared at
/// `crane::obj`) as one branch of a match whose value is passed to a
/// template function.  The branch is lowered in an immediately invoked
/// lambda that states no result type, so nothing says what to recover the
/// box at and the lambda returns a `crane::obj`: "no matching function for
/// call to 'psize'" (under CRANE_CHECK_IR, "argument, unbox").  Expected:
/// `e = 0`.  Present at 081553f85.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include "shared_block.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

struct Datatypes {
  template <typename T1> static T1 id(T1 x);
};

struct IdBranchBoxUnrecovered {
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

    template <typename CraneU>
    ptree(const ptree<CraneU> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename ptree<CraneU>::PLeaf>(
                    _other.v())) {
              return PLeaf{};
            } else {
              const auto &[a0, a1, a2] =
                  std::get<typename ptree<CraneU>::PNode>(_other.v());
              return PNode{
                  (a0 ? std::make_shared<ptree<A>>(crane_convert<ptree<A>>(*a0))
                      : nullptr),
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const CraneU &>) {
                      return crane_convert<A>(a1);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  (a2 ? std::make_shared<ptree<A>>(crane_convert<ptree<A>>(*a2))
                      : nullptr)};
            }
          }()) {}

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
  };

  template <typename T1, typename T2, typename F1>
  static T2 ptree_rect(T2 f, F1 &&f0, const ptree<T1> &p) {
    if (std::holds_alternative<typename ptree<T1>::PLeaf>(p.v())) {
      return f;
    } else {
      const auto &[a0, a1, a2] = std::get<typename ptree<T1>::PNode>(p.v());
      return f0(*a0, ptree_rect<T1, T2>(f, f0, *a0), a1, *a2,
                ptree_rect<T1, T2>(f, f0, *a2));
    }
  }

  template <typename T1, typename T2, typename F1>
  static T2 ptree_rec(T2 f, F1 &&f0, const ptree<T1> &p) {
    return ptree_rect<T1, T2>(std::move(f), f0, p);
  }

  template <typename T1> static uint64_t psize(const ptree<T1> &t) {
    if (std::holds_alternative<typename ptree<T1>::PLeaf>(t.v())) {
      return 0;
    } else {
      const auto &[a0, _, a2] = std::get<typename ptree<T1>::PNode>(t.v());
      return ((psize<T1>(*a0) + psize<T1>(*a2)) + 1);
    }
  }

  static inline const uint64_t e = psize<uint64_t>([]() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto id_1 = crane::immortal(
        Datatypes::template id<crane::fn<ptree<uint64_t>(uint64_t)>>(
            [](uint64_t) { return ptree<uint64_t>::pleaf(); }));
    uint64_t m = 8;
    return id_1(m);
  }());
};

template <typename T1> T1 Datatypes::id(T1 x) { return x; }
