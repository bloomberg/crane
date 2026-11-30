#pragma once
/// @file
/// Found by Ephyra (round 19). `Crane Bake` of closed constants whose type
/// holds Rocq's primitive `string`, which <tt>Mapping\.Std</tt> maps to
/// `std::string` with a typed mapping.  Both constants are baked and the
/// program prints `abcd` and `ab`.
///
/// Fixed: the bake check refused them ("is a value of the opaque type
/// Corelib.Strings.PrimString.string, which has no definition to bake").
/// <tt>Bake\.check</tt> ran before any extraction had discovered the typed
/// mappings, so <tt>Table\.is_custom</tt> saw no `TypeMapping` instance; it now
/// discovers them first, and accepts a primitive type.  Inside a
/// constructor field the refusal also repeated ", in a constructor field,"
/// once per level.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <memory>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <variant>

#include "crane_bake.h"
extern const crane::bake::image crane_baked_words_56303450632f;
extern const crane::bake::image crane_baked_greeting_5eb3a447a71f;

template <typename A> struct List;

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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
          }
        }()) {}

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

  /// Head and tail
  A hd(A default0) const {
    if (std::holds_alternative<typename List<A>::Nil>(this->v())) {
      return default0;
    } else {
      const auto &[a0, _] = std::get<typename List<A>::Cons>(this->v());
      return a0;
    }
  }
};

struct BakePrimString {
  static inline const std::string greeting =
      crane::bake::read<std::string>(crane_baked_greeting_5eb3a447a71f);
  static inline const List<std::string> words =
      crane::bake::read<List<std::string>>(crane_baked_words_56303450632f);
  static inline const std::string first_word = words.hd("");
};
