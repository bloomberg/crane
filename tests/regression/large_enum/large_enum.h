#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct LargeEnum {
  enum class Color {
    RED,
    ORANGE,
    YELLOW,
    GREEN,
    BLUE,
    INDIGO,
    VIOLET,
    BLACK,
    WHITE,
    GRAY,
    BROWN,
    PINK
  };

  template <typename P>
  static P color_rect(P red, P orange, P yellow, P green, P blue, P indigo,
                      P violet, P black, P white, P gray, P brown, P pink,
                      Color c) {
    switch (c) {
    case Color::RED: {
      return red;
    }
    case Color::ORANGE: {
      return orange;
    }
    case Color::YELLOW: {
      return yellow;
    }
    case Color::GREEN: {
      return green;
    }
    case Color::BLUE: {
      return blue;
    }
    case Color::INDIGO: {
      return indigo;
    }
    case Color::VIOLET: {
      return violet;
    }
    case Color::BLACK: {
      return black;
    }
    case Color::WHITE: {
      return white;
    }
    case Color::GRAY: {
      return gray;
    }
    case Color::BROWN: {
      return brown;
    }
    case Color::PINK: {
      return pink;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P color_rec(P red, P orange, P yellow, P green, P blue, P indigo,
                     P violet, P black, P white, P gray, P brown, P pink,
                     Color c) {
    return color_rect<P>(std::move(red), std::move(orange), std::move(yellow),
                         std::move(green), std::move(blue), std::move(indigo),
                         std::move(violet), std::move(black), std::move(white),
                         std::move(gray), std::move(brown), std::move(pink), c);
  }

  static uint64_t color_to_nat(Color c);
  static bool is_warm(Color c);
  static bool is_neutral(Color c);

  struct tok {
    // TYPES
    struct TNum {
      uint64_t a0;
    };

    struct TPlus {};

    struct TMinus {};

    struct TStar {};

    struct TSlash {};

    struct TLParen {};

    struct TRParen {};

    struct TEq {};

    struct TBang {};

    struct TSemicolon {};

    struct TIdent {
      uint64_t a0;
    };

    struct TEOF {};

    using variant_t =
        std::variant<TNum, TPlus, TMinus, TStar, TSlash, TLParen, TRParen, TEq,
                     TBang, TSemicolon, TIdent, TEOF>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tok() {}

    explicit tok(TNum _v) : v_(std::move(_v)) {}

    explicit tok(TPlus _v) : v_(_v) {}

    explicit tok(TMinus _v) : v_(_v) {}

    explicit tok(TStar _v) : v_(_v) {}

    explicit tok(TSlash _v) : v_(_v) {}

    explicit tok(TLParen _v) : v_(_v) {}

    explicit tok(TRParen _v) : v_(_v) {}

    explicit tok(TEq _v) : v_(_v) {}

    explicit tok(TBang _v) : v_(_v) {}

    explicit tok(TSemicolon _v) : v_(_v) {}

    explicit tok(TIdent _v) : v_(std::move(_v)) {}

    explicit tok(TEOF _v) : v_(_v) {}

    static tok tnum(uint64_t a0) { return tok(TNum{a0}); }

    static tok tplus() { return tok(TPlus{}); }

    static tok tminus() { return tok(TMinus{}); }

    static tok tstar() { return tok(TStar{}); }

    static tok tslash() { return tok(TSlash{}); }

    static tok tlparen() { return tok(TLParen{}); }

    static tok trparen() { return tok(TRParen{}); }

    static tok teq() { return tok(TEq{}); }

    static tok tbang() { return tok(TBang{}); }

    static tok tsemicolon() { return tok(TSemicolon{}); }

    static tok tident(uint64_t a0) { return tok(TIdent{a0}); }

    static tok teof() { return tok(TEOF{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &>
  static P tok_rect(F &&tNum, P tPlus, P tMinus, P tStar, P tSlash, P tLParen,
                    P tRParen, P tEq, P tBang, P tSemicolon, G &&tIdent, P tEOF,
                    const tok &t) {
    if (std::holds_alternative<tok::TNum>(t.v())) {
      const auto &[n] = std::get<tok::TNum>(t.v());
      return tNum(n);
    } else if (std::holds_alternative<tok::TPlus>(t.v())) {
      return tPlus;
    } else if (std::holds_alternative<tok::TMinus>(t.v())) {
      return tMinus;
    } else if (std::holds_alternative<tok::TStar>(t.v())) {
      return tStar;
    } else if (std::holds_alternative<tok::TSlash>(t.v())) {
      return tSlash;
    } else if (std::holds_alternative<tok::TLParen>(t.v())) {
      return tLParen;
    } else if (std::holds_alternative<tok::TRParen>(t.v())) {
      return tRParen;
    } else if (std::holds_alternative<tok::TEq>(t.v())) {
      return tEq;
    } else if (std::holds_alternative<tok::TBang>(t.v())) {
      return tBang;
    } else if (std::holds_alternative<tok::TSemicolon>(t.v())) {
      return tSemicolon;
    } else if (std::holds_alternative<tok::TIdent>(t.v())) {
      const auto &[n] = std::get<tok::TIdent>(t.v());
      return tIdent(n);
    } else {
      return tEOF;
    }
  }

  template <typename P, typename F, typename G>
  static P tok_rec(F &&tNum, P tPlus, P tMinus, P tStar, P tSlash, P tLParen,
                   P tRParen, P tEq, P tBang, P tSemicolon, G &&tIdent, P tEOF,
                   const tok &t) {
    return tok_rect<P>(tNum, std::move(tPlus), std::move(tMinus),
                       std::move(tStar), std::move(tSlash), std::move(tLParen),
                       std::move(tRParen), std::move(tEq), std::move(tBang),
                       std::move(tSemicolon), tIdent, std::move(tEOF), t);
  }

  static uint64_t tok_to_nat(const tok &t);
  static bool is_operator(const tok &t);
  static inline const uint64_t test_red = color_to_nat(Color::RED);
  static inline const uint64_t test_pink = color_to_nat(Color::PINK);
  static inline const bool test_warm_red = is_warm(Color::RED);
  static inline const bool test_warm_blue = is_warm(Color::BLUE);
  static inline const bool test_neutral_black = is_neutral(Color::BLACK);
  static inline const bool test_neutral_red = is_neutral(Color::RED);
  static inline const uint64_t test_tok_num = tok_to_nat(tok::tnum(42));
  static inline const uint64_t test_tok_plus = tok_to_nat(tok::tplus());
  static inline const uint64_t test_tok_ident = tok_to_nat(tok::tident(3));
  static inline const uint64_t test_tok_eof = tok_to_nat(tok::teof());
  static inline const bool test_is_op_plus = is_operator(tok::tplus());
  static inline const bool test_is_op_num = is_operator(tok::tnum(0));
};
