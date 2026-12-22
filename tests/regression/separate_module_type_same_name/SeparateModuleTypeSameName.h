#pragma once
/// @file
/// Under separate extraction a type's struct has its name capitalized. In a
/// module inside another, an inductive type of the module's own name would then
/// be a member of the name of its class, which C++ refuses: it keeps the name
/// as declared, `Outer::Stack::stack`. Expected: `t = 2`.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <utility>
#include <variant>

namespace SeparateModuleTypeSameName {
struct Outer {
  struct Stack {
    struct stack {
      // TYPES
      struct Empty {};

      struct Push {
        uint64_t a0;
        std::shared_ptr<stack> a1;
      };

      using variant_t = std::variant<Empty, Push>;

    private:
      // DATA
      variant_t v_;

    public:
      // CREATORS
      stack() {}

      explicit stack(Empty _v) : v_(_v) {}

      explicit stack(Push _v) : v_(std::move(_v)) {}

      static stack empty() { return stack(Empty{}); }

      static stack push(uint64_t a0, crane::shared_child_slot<stack> a1) {
        return stack(Push{a0, a1.take()});
      }

      static stack of(std::initializer_list<uint64_t> xs) {
        stack l = stack::empty();
        for (auto &x : std::views::reverse(xs)) {
          l = stack::push(x, std::move(l));
        }
        return l;
      }

      // MANIPULATORS
      ~stack() {
        // Release the children this node alone owns in a loop, not recursively,
        // so a deep value cannot overflow the stack.
        auto _next = [&](variant_t &_v) -> std::shared_ptr<stack> {
          if (auto *_alt = std::get_if<Push>(&_v)) {
            if (_alt->a1 && _alt->a1.use_count() == 1) {
              std::atomic_thread_fence(std::memory_order_acquire);
              return std::move(_alt->a1);
            }
          }
          return nullptr;
        };
        std::shared_ptr<stack> _cur = _next(v_mut());
        while (_cur) {
          _cur = _next(_cur->v_mut());
        }
      }

      stack(const stack &) = default;
      stack &operator=(const stack &) = default;
      stack(stack &&) = default;
      stack &operator=(stack &&) = default;

      inline variant_t &v_mut() { return v_; }

      // ACCESSORS
      const variant_t &v() const { return v_; }

      uint64_t size() const {
        std::size_t _pending = 0;
        const stack *cur = this;
        while (const auto *p = std::get_if<Push>(&cur->v())) {
          const auto &[_, r] = *p;
          ++_pending;
          cur = r.get();
        }
        return _pending;
      }
    };
  };
};

inline constexpr uint64_t t = 2;
} // namespace SeparateModuleTypeSameName
