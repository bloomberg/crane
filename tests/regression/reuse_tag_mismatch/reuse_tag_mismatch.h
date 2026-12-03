#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct ReuseTagMismatch {
  /// BUG HYPOTHESIS: The reuse optimization mutates variant fields in-place
  /// when use_count() == 1 and the tail constructor has the same arity as the
  /// matched constructor, even when they are DIFFERENT constructors. This
  /// leaves the variant with the WRONG tag — the original matched constructor
  /// tag persists instead of changing to the tail constructor.
  ///
  /// The reuse optimization fires when:
  /// 1. The scrutinee is "owned" (escapes in some code path)
  /// 2. The tail constructor has the same arity as the matched constructor
  /// 3. same_inductive holds (same type)
  /// 4. use_count() == 1 at runtime
  ///
  /// It does NOT check that matched_ctor == tail_ctor.
  struct direction {
    // TYPES
    struct GoUp {
      uint64_t a0;
    };

    struct GoDown {
      uint64_t a0;
    };

    using variant_t = std::variant<GoUp, GoDown>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    direction() {}

    explicit direction(GoUp _v) : v_(std::move(_v)) {}

    explicit direction(GoDown _v) : v_(std::move(_v)) {}

    static direction goup(uint64_t a0) { return direction(GoUp{a0}); }

    static direction godown(uint64_t a0) { return direction(GoDown{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &>
  static P direction_rect(F &&goUp, G &&goDown, const direction &d) {
    if (std::holds_alternative<direction::GoUp>(d.v())) {
      const auto &[n] = std::get<direction::GoUp>(d.v());
      return goUp(n);
    } else {
      const auto &[n] = std::get<direction::GoDown>(d.v());
      return goDown(n);
    }
  }

  template <typename P, typename F, typename G>
  static P direction_rec(F &&goUp, G &&goDown, const direction &d) {
    return direction_rect<P>(goUp, goDown, d);
  }

  /// The 'else d' branch causes d to escape (returned in tail position). This
  /// makes d "owned" (infer_owned_params marks it). The 'then' branch's match
  /// has reuse candidates because:
  /// - GoUp/GoDown are the same inductive (direction)
  /// - Both have arity 1 But GoUp and GoDown are DIFFERENT constructors.
  static direction id_or_flip(const direction &d, bool flip_flag);
  /// test1: flip GoUp 42 -\> should be GoDown 42. Match on the result:
  /// - GoUp _ =\> 1 (wrong, reuse bug would make this match)
  /// - GoDown _ =\> 2 (correct)
  static inline const uint64_t test1 =
      (std::holds_alternative<direction::GoUp>(
           id_or_flip(direction::goup(42), true).v()) ? UINT64_C(1)
                                                      : UINT64_C(2));
  /// test2: no flip -\> should be GoUp 42 unchanged.
  static inline const uint64_t test2 =
      (std::holds_alternative<direction::GoUp>(
           id_or_flip(direction::goup(42), false).v()) ? UINT64_C(1)
                                                       : UINT64_C(2));
  /// test3: flip GoDown 100 -\> should be GoUp 100.
  static inline const uint64_t test3 =
      (std::holds_alternative<direction::GoUp>(
           id_or_flip(direction::godown(100), true).v()) ? UINT64_C(3)
                                                         : UINT64_C(4));
  /// test4: use the flipped value's payload.
  static inline const uint64_t test4 = []() {
    auto &&_sv = id_or_flip(direction::goup(10), true);
    if (std::holds_alternative<direction::GoUp>(_sv.v())) {
      const auto &[n] = std::get<direction::GoUp>(_sv.v());
      return n + 1000;
    } else {
      const auto &[n] = std::get<direction::GoDown>(_sv.v());
      return n;
    }
  }();
};
