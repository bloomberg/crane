#pragma once
/// @file
/// WIP test: any_cast\<deque\<any\>\> when element type is concrete.
/// Reproduces a crash in parse-a-lot's JSON grammar actions.
///
/// Pattern: a sigT value where the dependent type is \`list T\`.
/// When the value is extracted (projT2), Crane should generate
/// any_cast\<deque\<T\>\> but may generate any_cast\<deque\<any\>\>.
///
/// Also tests the dual bug: when the dependent type is just T (not a list),
/// Crane may omit the any_cast entirely and use the std::any directly.

#include "obj.h"
#include <cstdint>
#include <deque>
#include <utility>
#include <variant>

#include "Specif.h"

namespace DequeElementCast {
struct DequeElementCast {
  struct Val {
    // TYPES
    struct VNum {
      uint64_t n;
    };

    struct VStr {
      uint64_t s;
    };

    using variant_t = std::variant<VNum, VStr>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    Val() {}

    explicit Val(VNum _v) : v_(std::move(_v)) {}

    explicit Val(VStr _v) : v_(std::move(_v)) {}

    static Val vnum(uint64_t n) { return Val(VNum{n}); }

    static Val vstr(uint64_t s) { return Val(VStr{s}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  enum class Nonterm { NT_ITEM, NT_ITEMS };
  using sem_ty = crane::obj;
  using grammar_entry = Specif::SigT<Nonterm, sem_ty>;

  static const grammar_entry &items_value() {
    static const grammar_entry v =
        Specif::template SigT<Nonterm, crane::obj>::existt(
            Nonterm::NT_ITEMS, [](auto _a0, auto _a1) {
              _a1.push_front(_a0);
              return _a1;
            }(crane::obj(Val::vnum(UINT64_C(42))), [](auto _a0, auto _a1) {
              _a1.push_front(_a0);
              return _a1;
            }(crane::obj(Val::vstr(UINT64_C(7))), [](auto _a0, auto _a1) {
              _a1.push_front(_a0);
              return _a1;
            }(crane::obj(Val::vnum(UINT64_C(3))), std::deque<crane::obj>{}))));
    return v;
  }

  static const grammar_entry &item_value() {
    static const grammar_entry v =
        Specif::template SigT<Nonterm, crane::obj>::existt(
            Nonterm::NT_ITEM, Val::vnum(UINT64_C(99)));
    return v;
  }

  /// Process only the ITEMS case to isolate the deque\<any\> bug
  static uint64_t count_items(const Specif::SigT<Nonterm, crane::obj> &e);
  /// Process the ITEM case to test the missing any_cast bug
  static uint64_t get_item_num(const Specif::SigT<Nonterm, crane::obj> &e);

  static const uint64_t &test_count() {
    static const uint64_t v = count_items(items_value());
    return v;
  }

  static const uint64_t &test_item_num() {
    static const uint64_t v = get_item_num(item_value());
    return v;
  }
};
} // namespace DequeElementCast
