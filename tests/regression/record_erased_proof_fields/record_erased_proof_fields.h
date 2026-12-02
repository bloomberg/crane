#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }
};

struct RecordErasedProofFieldsCase {
  enum class ItemKind { KINDA, KINDB, KINDC, KINDD, KINDE, KINDF, KINDG };

  template <typename P>
  static P ItemKind_rect(P f, P f0, P f1, P f2, P f3, P f4, P f5, ItemKind i) {
    switch (i) {
    case ItemKind::KINDA: {
      return f;
    }
    case ItemKind::KINDB: {
      return f0;
    }
    case ItemKind::KINDC: {
      return f1;
    }
    case ItemKind::KINDD: {
      return f2;
    }
    case ItemKind::KINDE: {
      return f3;
    }
    case ItemKind::KINDF: {
      return f4;
    }
    case ItemKind::KINDG: {
      return f5;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P ItemKind_rec(P f, P f0, P f1, P f2, P f3, P f4, P f5, ItemKind i) {
    return ItemKind_rect<P>(std::move(f), std::move(f0), std::move(f1),
                            std::move(f2), std::move(f3), std::move(f4),
                            std::move(f5), i);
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

  template <typename P, typename F0, typename F1>
    requires std::is_invocable_r_v<P, F0 &, const ItemKind &> &&
             std::is_invocable_r_v<P, F1 &, const ItemKind &>
  static P StoredTag_rect(F0 &&f, F1 &&f0, const StoredTag &s) {
    if (std::holds_alternative<StoredTag::TagPrimary>(s.v())) {
      const auto &[i] = std::get<StoredTag::TagPrimary>(s.v());
      return f(i);
    } else {
      const auto &[i] = std::get<StoredTag::TagSecondary>(s.v());
      return f0(i);
    }
  }

  template <typename P, typename F0, typename F1>
  static P StoredTag_rec(F0 &&f, F1 &&f0, const StoredTag &s) {
    return StoredTag_rect<P>(f, f0, s);
  }

  enum class TraceBucket { BUCKETA, BUCKETB, BUCKETC };

  template <typename P>
  static P TraceBucket_rect(P f, P f0, P f1, TraceBucket t) {
    switch (t) {
    case TraceBucket::BUCKETA: {
      return f;
    }
    case TraceBucket::BUCKETB: {
      return f0;
    }
    case TraceBucket::BUCKETC: {
      return f1;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P TraceBucket_rec(P f, P f0, P f1, TraceBucket t) {
    return TraceBucket_rect<P>(std::move(f), std::move(f0), std::move(f1), t);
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
