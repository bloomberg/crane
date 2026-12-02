#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <algorithm>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

template <typename A> struct List;

struct LoopifyListOfLists {
  static List<uint64_t> intercalate(const List<uint64_t> &sep,
                                    const List<List<uint64_t>> &ll);
  static List<uint64_t> map_hd(const List<List<uint64_t>> &ll);
  static List<List<uint64_t>> map_tl(const List<List<uint64_t>> &ll);
  static bool all_empty(const List<List<uint64_t>> &ll);
  static List<List<uint64_t>> transpose_fuel(uint64_t fuel,
                                             const List<List<uint64_t>> &ll);
  static uint64_t list_len(const List<uint64_t> &l);
  static uint64_t total_length(const List<List<uint64_t>> &ll);
  static List<List<uint64_t>> transpose(const List<List<uint64_t>> &ll);
  static List<uint64_t> flatten(const List<List<uint64_t>> &ll);
  static uint64_t count_total(const List<List<uint64_t>> &ll);
  static List<uint64_t> firsts(const List<List<uint64_t>> &ll);
  static bool all_nil(const List<List<uint64_t>> &ll);
  static List<std::pair<List<uint64_t>, List<uint64_t>>>
  zip_lists(const List<List<uint64_t>> &ll1, const List<List<uint64_t>> &ll2);
  static uint64_t max_length(const List<List<uint64_t>> &ll);
};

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
