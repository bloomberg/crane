#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }
};

struct RecordErasedProofFieldsCase {
  enum class ItemKind { KINDA, KINDB, KINDC, KINDD, KINDE, KINDF, KINDG };

  template <typename P>
  static P ItemKind_rect(P kindA, P kindB, P kindC, P kindD, P kindE, P kindF,
                         P kindG, ItemKind i) {
    switch (i) {
    case ItemKind::KINDA: {
      return kindA;
    }
    case ItemKind::KINDB: {
      return kindB;
    }
    case ItemKind::KINDC: {
      return kindC;
    }
    case ItemKind::KINDD: {
      return kindD;
    }
    case ItemKind::KINDE: {
      return kindE;
    }
    case ItemKind::KINDF: {
      return kindF;
    }
    case ItemKind::KINDG: {
      return kindG;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P ItemKind_rec(P kindA, P kindB, P kindC, P kindD, P kindE, P kindF,
                        P kindG, ItemKind i) {
    return ItemKind_rect<P>(
        std::move(kindA), std::move(kindB), std::move(kindC), std::move(kindD),
        std::move(kindE), std::move(kindF), std::move(kindG), i);
  }

  struct StoredTag {
    // TYPES
    struct TagPrimary {
      ItemKind a0;
    };

    struct TagSecondary {
      ItemKind a0;
    };

    using variant_t = std::variant<TagPrimary, TagSecondary>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    StoredTag() {}

    explicit StoredTag(TagPrimary _v) : v_(std::move(_v)) {}

    explicit StoredTag(TagSecondary _v) : v_(std::move(_v)) {}

    static StoredTag tagprimary(ItemKind a0) {
      return StoredTag(TagPrimary{a0});
    }

    static StoredTag tagsecondary(ItemKind a0) {
      return StoredTag(TagSecondary{a0});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const ItemKind &> &&
             std::is_invocable_r_v<P, G &, const ItemKind &>
  static P StoredTag_rect(F &&tagPrimary, G &&tagSecondary,
                          const StoredTag &s) {
    if (std::holds_alternative<StoredTag::TagPrimary>(s.v())) {
      const auto &[i] = std::get<StoredTag::TagPrimary>(s.v());
      return tagPrimary(i);
    } else {
      const auto &[i] = std::get<StoredTag::TagSecondary>(s.v());
      return tagSecondary(i);
    }
  }

  template <typename P, typename F, typename G>
  static P StoredTag_rec(F &&tagPrimary, G &&tagSecondary, const StoredTag &s) {
    return StoredTag_rect<P>(tagPrimary, tagSecondary, s);
  }

  enum class TraceBucket { BUCKETA, BUCKETB, BUCKETC };

  template <typename P>
  static P TraceBucket_rect(P bucketA, P bucketB, P bucketC, TraceBucket t) {
    switch (t) {
    case TraceBucket::BUCKETA: {
      return bucketA;
    }
    case TraceBucket::BUCKETB: {
      return bucketB;
    }
    case TraceBucket::BUCKETC: {
      return bucketC;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P TraceBucket_rec(P bucketA, P bucketB, P bucketC, TraceBucket t) {
    return TraceBucket_rect<P>(std::move(bucketA), std::move(bucketB),
                               std::move(bucketC), t);
  }

  struct PrimaryRecord {
    ItemKind primary_left_kind;
    ItemKind primary_right_kind;
    StoredTag primary_tag;
  };

  struct ErasedProofRecord {
    TraceBucket erased_bucket;
  };

  static uint64_t kind_code(ItemKind k);
  static uint64_t tag_code(const StoredTag &t);
  static uint64_t bucket_code(TraceBucket b);
  static StoredTag bucket_to_tag(TraceBucket b);
  static inline const PrimaryRecord sample_primary_record = PrimaryRecord{
      ItemKind::KINDC, ItemKind::KINDE, StoredTag::tagprimary(ItemKind::KINDC)};
  static inline const ErasedProofRecord sample_erased_proof_record =
      ErasedProofRecord{TraceBucket::BUCKETC};
  static uint64_t left_kind_code_of(const PrimaryRecord &r);
  static uint64_t right_kind_code_of(const PrimaryRecord &r);
  static uint64_t tag_code_of(const PrimaryRecord &r);
  static uint64_t bucket_code_of(const ErasedProofRecord &r);
  static List<uint64_t> trace_codes_of(const PrimaryRecord &primary,
                                       const ErasedProofRecord &erased);
  static uint64_t trace_checksum_of(const PrimaryRecord &primary,
                                    const ErasedProofRecord &erased);
  static inline const uint64_t sample_left_kind_code =
      left_kind_code_of(sample_primary_record);
  static inline const uint64_t sample_right_kind_code =
      right_kind_code_of(sample_primary_record);
  static inline const uint64_t sample_tag_code =
      tag_code_of(sample_primary_record);
  static inline const uint64_t sample_bucket_code =
      bucket_code_of(sample_erased_proof_record);
  static inline const uint64_t sample_trace_checksum =
      trace_checksum_of(sample_primary_record, sample_erased_proof_record);
};
