#pragma once
/// @file

#include <conslist.h>
#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct ListDef {
  template <typename A, typename B, typename F0>
  static crane::list<B> map(F0 &&f, const crane::list<A> &l);
};

/// A rose tree whose children are a mapped container with a `Boxed Element`
/// wrapper, as ParseALot maps lists: the element is boxed exactly where it
/// recurses through the container, so `list rose` is
/// `crane::list<crane::box<rose>>` while `list nat` stays unboxed.
struct BoxedElementRoseTree {
  struct rose {
    // TYPES
    struct Node {
      uint64_t n;
      crane::list<crane::box<rose>> kids;
    };

    using variant_t = std::variant<Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    rose() {}

    explicit rose(Node _v) : v_(std::move(_v)) {}

    static rose node(uint64_t n, crane::list<crane::box<rose>> kids) {
      return rose(Node{n, std::move(kids)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &,
                                   const crane::list<crane::box<rose>> &>
  static P rose_rect(F0 &&f, const rose &r) {
    const auto &[n, kids] = std::get<rose::Node>(r.v());
    return f(n, kids);
  }

  template <typename P, typename F0> static P rose_rec(F0 &&f, const rose &r) {
    return rose_rect<P>(f, r);
  }

  static uint64_t size(const rose &r);
  static uint64_t total(const rose &r);
  static crane::list<uint64_t> labels(const rose &r);
  static inline const rose sample =
      rose::node(
          UINT64_C(1),
          crane::cons(
              rose::node(UINT64_C(2), crane::list<crane::box<rose>>{}),
              crane::cons(
                  rose::node(
                      UINT64_C(3),
                      crane::cons(
                          rose::node(UINT64_C(4),
                                     crane::list<crane::box<rose>>{}),
                          crane::cons(
                              rose::node(UINT64_C(5),
                                         crane::list<crane::box<rose>>{}),
                              crane::list<crane::box<rose>>{}))),
                  crane::cons(
                      rose::node(UINT64_C(6), crane::list<crane::box<rose>>{}),
                      crane::list<crane::box<rose>>{}))));
  static inline const uint64_t sample_size = size(sample);
  static inline const uint64_t sample_total = total(sample);
  static inline const crane::list<uint64_t> sample_labels = labels(sample);
};

template <typename A, typename B, typename F0>
crane::list<B> ListDef::map(F0 &&f, const crane::list<A> &l) {
  if (l.empty()) {
    return crane::list<B>{};
  }
  const A &a = l.front();
  crane::list<A> l0 = l.tail();
  return crane::cons(f(a), map<A, B>(f, l0));
}
