#pragma once
/// @file
/// `Set Crane SharedVariant`: a type alias of a shared variant
/// (`Definition parts := list string`) is held as the variant is.

#include "crane_variant.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <optional>
#include <ranges>
#include <type_traits>
#include <utility>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    crane::shared_box<List<A>> l;
  };

  using variant_t = crane::shared_variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, List<A> l) {
    return List<A>(
        Cons{std::move(a), crane::shared_box<List<A>>::make(std::move(l))});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = crane::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

/// Definition of ascii character as a 8 bits constructor.
struct Ascii {
  // DATA
  bool a0;
  bool a1;
  bool a2;
  bool a3;
  bool a4;
  bool a5;
  bool a6;
  bool a7;

  // ACCESSORS
  Ascii clone() const { return {a0, a1, a2, a3, a4, a5, a6, a7}; }

  // CREATORS
  static Ascii ascii0(bool a0, bool a1, bool a2, bool a3, bool a4, bool a5,
                      bool a6, bool a7) {
    return {a0, a1, a2, a3, a4, a5, a6, a7};
  }
};

/// Implementation of string as list of ascii characters.
struct String {
  // TYPES
  struct EmptyString {};

  struct String0 {
    Ascii a0;
    crane::shared_box<String> a1;
  };

  using variant_t = crane::shared_variant<EmptyString, String0>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  String() {}

  explicit String(EmptyString _v) : v_(_v) {}

  explicit String(String0 _v) : v_(std::move(_v)) {}

  static String emptystring() { return String(EmptyString{}); }

  static String string0(Ascii a0, String a1) {
    return String(
        String0{std::move(a0), crane::shared_box<String>::make(std::move(a1))});
  }

  static String of(std::initializer_list<Ascii> xs) {
    String l = String::emptystring();
    for (auto &x : std::views::reverse(xs)) {
      l = String::string0(x, std::move(l));
    }
    return l;
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct AliasSlot {
  using parts = List<String>;

  struct expr {
    // TYPES
    struct ELit {
      String s;
    };

    struct EAdd {
      crane::shared_box<expr> a;
      crane::shared_box<expr> b;
    };

    using variant_t = crane::shared_variant<ELit, EAdd>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    expr() {}

    explicit expr(ELit _v) : v_(std::move(_v)) {}

    explicit expr(EAdd _v) : v_(std::move(_v)) {}

    static expr elit(String s) { return expr(ELit{std::move(s)}); }

    static expr eadd(expr a, expr b) {
      return expr(EAdd{crane::shared_box<expr>::make(std::move(a)),
                       crane::shared_box<expr>::make(std::move(b))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const String &>
  static P expr_rect(F &&eLit, G &&eAdd, const expr &e) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const expr *e;
    };

    struct _after_first_expr_rect {
      crane::shared_box<expr> a;
      const expr *b;
    };

    struct _after_second_expr_rect {
      crane::shared_box<expr> a;
      const expr *b;
      P expr_rect_result;
    };

    using _frame =
        std::variant<_call, _after_first_expr_rect, _after_second_expr_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&e});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (crane::holds_alternative<_call>(_popped)) {
        const expr &e = *crane::get<_call>(_popped).e;
        _stack.pop_back();
        if (crane::holds_alternative<expr::ELit>(e.v())) {
          const auto &[s] = crane::get<expr::ELit>(e.v());
          _result = eLit(s);
        } else {
          const auto &[a, b] = crane::get<expr::EAdd>(e.v());
          _stack.emplace_back(_after_first_expr_rect{a, b.get()});
          _stack.emplace_back(_call{a.get()});
        }
      } else if (crane::holds_alternative<_after_first_expr_rect>(_popped)) {
        const expr &b = *crane::get<_after_first_expr_rect>(_popped).b;
        auto [a, _] = std::move(crane::get<_after_first_expr_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_expr_rect{std::move(a), &b, std::move(_result)});
        _stack.emplace_back(_call{&b});
      } else {
        const expr &b = *crane::get<_after_second_expr_rect>(_popped).b;
        auto [a, _, expr_rect_result] =
            std::move(crane::get<_after_second_expr_rect>(_popped));
        _stack.pop_back();
        _result = eAdd(*a, std::move(expr_rect_result), b, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G>
  static P expr_rec(F &&eLit, G &&eAdd, const expr &e) {
    return expr_rect<P>(eLit, eAdd, e);
  }

  static parts expr_parts(const expr &e, const List<String> &k);
  /// Each of @p xs with a comma after it, then @p k: a loop that fills the tail
  /// of the cell before, a cell whose type is the alias.
  static parts comma_parts(const List<String> &xs, List<String> k);

  struct line {
    uint64_t l_indent;
    parts l_text;
  };

  static line line_of(const expr &e);
  static uint64_t count(const expr &e);
  static inline const uint64_t sample = count(expr::eadd(
      expr::eadd(
          expr::elit(String::string0(Ascii::ascii0(true, false, false, false,
                                                   false, true, true, false),
                                     String::emptystring())),
          expr::elit(String::string0(Ascii::ascii0(false, true, false, false,
                                                   false, true, true, false),
                                     String::emptystring()))),
      expr::elit(String::string0(
          Ascii::ascii0(true, true, false, false, false, true, true, false),
          String::emptystring()))));
  static inline const uint64_t commas =
      comma_parts(
          List<String>::of(
              {String::string0(Ascii::ascii0(true, false, false, false, false,
                                             true, true, false),
                               String::emptystring()),
               String::string0(Ascii::ascii0(false, true, false, false, false,
                                             true, true, false),
                               String::emptystring()),
               String::string0(Ascii::ascii0(true, true, false, false, false,
                                             true, true, false),
                               String::emptystring())}),
          List<String>::cons(
              String::of({Ascii::ascii0(true, false, true, false, false, true,
                                        true, false),
                          Ascii::ascii0(false, true, true, true, false, true,
                                        true, false),
                          Ascii::ascii0(false, false, true, false, false, true,
                                        true, false)}),
              List<String>::nil()))
          .length();
};
