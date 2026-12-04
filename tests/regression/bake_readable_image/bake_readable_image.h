#pragma once
/// @file
/// `Crane Bake`'s image as a reader of the generated file sees it: one row per
/// node with a comment naming its constructor and fields, strings as C++ string
/// literals, scoped enumerators by name. The values cover what the comments and
/// the text must spell: a rose tree whose children are a `crane::list` of boxed
/// elements (the list's cells are nodes, and one list is the suffix of another:
/// shared), strings with a quote, a backslash, control bytes and a hex digit
/// after an escape, a negative `Z` and a negative float. The program checks the
/// values and that the shared suffix is one list again.

#include <conslist.h>
#include <cstdint>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>

#include "crane_bake.h"
extern const crane::bake::image crane_baked_forest_ac321626c191;
extern const crane::bake::image crane_baked_numbers_f28e8ab85c63;
extern const crane::bake::image crane_baked_odd_strings_48cd7c9a95e8;

struct ListDef {
  template <typename A, typename B, typename F>
  static crane::list<B> map(F &&f, const crane::list<A> &l);
};

struct List {
  template <typename A, typename B, typename F>
  static A fold_left(F &&f, const crane::list<B> &l, A a0);
};

struct BakeReadableImage {
  enum class Color { RED, GREEN, BLUE };

  template <typename P> static P color_rect(P red, P green, P blue, Color c) {
    switch (c) {
    case Color::RED: {
      return red;
    }
    case Color::GREEN: {
      return green;
    }
    case Color::BLUE: {
      return blue;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P color_rec(P red, P green, P blue, Color c) {
    return color_rect<P>(std::move(red), std::move(green), std::move(blue), c);
  }

  struct rose {
    // TYPES
    struct Rose0 {
      std::string label;
      Color shade;
      crane::list<crane::box<rose>> kids;
    };

    using variant_t = std::variant<Rose0>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    rose() {}

    explicit rose(Rose0 _v) : v_(std::move(_v)) {}

    static rose rose0(std::string label, Color shade,
                      crane::list<crane::box<rose>> kids) {
      return rose(Rose0{std::move(label), shade, std::move(kids)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const std::string &, const Color &,
                                   const crane::list<crane::box<rose>> &>
  static P rose_rect(F &&rose0, const rose &r) {
    const auto &[label, shade, kids] = std::get<rose::Rose0>(r.v());
    return rose0(label, shade, kids);
  }

  template <typename P, typename F>
  static P rose_rec(F &&rose0, const rose &r) {
    return rose_rect<P>(rose0, r);
  }

  static rose leaf(const std::string &s, Color c);
  /// `BakeReadableImage::shared` is all of `"a"`'s children and the tail of
  /// `"d"`'s.
  static inline const crane::list<crane::box<rose>> shared = crane::cons(
      leaf("b", Color::GREEN),
      crane::cons(leaf("c", Color::BLUE), crane::list<crane::box<rose>>{}));
  static inline const crane::list<crane::box<rose>> forest =
      crane::bake::read<crane::list<crane::box<rose>>>(
          crane_baked_forest_ac321626c191);
  static inline const crane::list<std::string> odd_strings =
      crane::bake::read<crane::list<std::string>>(
          crane_baked_odd_strings_48cd7c9a95e8);
  static inline const std::pair<int64_t, double> numbers =
      crane::bake::read<std::pair<int64_t, double>>(
          crane_baked_numbers_f28e8ab85c63);
  static std::string labels(const rose &r);
  static inline const std::string all_labels =
      List::fold_left<std::string, rose>(
          [](const std::string &acc, const rose &r) -> std::string {
            return (acc + labels(r)).substr(0, 16777211);
          },
          forest,
          "");
  static inline const uint64_t blue_count = []() {
    return []() {
      auto count_impl = [](auto &_self_count, rose r) -> uint64_t {
        const auto &[_, c, ks] = std::get<rose::Rose0>(r.v());
        return [&]() {
          switch (std::move(c)) {
          case Color::BLUE: {
            return UINT64_C(1);
          }
          default: {
            return UINT64_C(0);
          }
          }
        }() + List::fold_left<uint64_t, rose>(
                  [=](uint64_t n, const rose &k) {
                    return n + _self_count(_self_count, k);
                  },
                  ks,
                  0);
      };
      auto count = [=, count_impl = std::move(count_impl)](rose r) -> uint64_t {
        return count_impl(count_impl, std::move(r));
      };
      return List::fold_left<uint64_t, rose>(
          [=, count = std::move(count)](uint64_t n, const rose &r) {
            return n + count(r);
          },
          forest,
          0);
    }();
  }();
  static inline const crane::list<int64_t> string_lengths =
      ListDef::map<std::string, int64_t>(
          [](std::string _x0) -> int64_t {
            return static_cast<int64_t>(std::string_view{_x0}.size());
          },
          odd_strings);
};

template <typename A, typename B, typename F>
crane::list<B> ListDef::map(F &&f, const crane::list<A> &l) {
  if (l.empty()) {
    return crane::list<B>{};
  }
  const A &a = l.front();
  crane::list<A> l0 = l.tail();
  return crane::cons(f(a), map<A, B>(f, l0));
}

template <typename A, typename B, typename F>
A List::fold_left(F &&f, const crane::list<B> &l, A a0) {
  if (l.empty()) {
    return a0;
  }
  const B &b = l.front();
  crane::list<B> l0 = l.tail();
  return fold_left<A, B>(f, l0, f(std::move(a0), b));
}
