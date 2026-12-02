#include "bake_text_trigraph.h"

Positive Pos::pred_double(const Positive &x) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    return Positive::xi(Positive::xo(crane::shared_child(p)));
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    return Positive::xi(pred_double(*p));
  } else {
    return Positive::xh();
  }
}

uint64_t Pos::to_nat(const Positive &x) {
  return iter_op<uint64_t>(
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      x,
      UINT64_C(1));
}

Z IntDef::double_(const Z &x) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return Z::z0();
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[p] = std::get<Z::Zpos>(x.v());
    return Z::zpos(Positive::xo(p));
  } else {
    const auto &[p] = std::get<Z::Zneg>(x.v());
    return Z::zneg(Positive::xo(p));
  }
}

Z IntDef::succ_double(const Z &x) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return Z::zpos(Positive::xh());
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[p] = std::get<Z::Zpos>(x.v());
    return Z::zpos(Positive::xi(p));
  } else {
    const auto &[p] = std::get<Z::Zneg>(x.v());
    return Z::zneg(Pos::pred_double(p));
  }
}

uint64_t BinInt::to_nat(const Z &z) {
  if (std::holds_alternative<Z::Zpos>(z.v())) {
    const auto &[p] = std::get<Z::Zpos>(z.v());
    return Pos::to_nat(p);
  } else {
    return 0;
  }
}

bool Uint63Axioms::is_zero(int64_t i) { return i == INT64_C(0); }

bool Uint63Axioms::is_even(int64_t i) { return is_zero(i & INT64_C(1)); }

Z Uint63Axioms::to_Z_rec(uint64_t n, int64_t i) {
  if (n == 0) {
    return Z::z0();
  }
  uint64_t n0 = n - 1;
  return is_even(i)
      ? IntDef::double_(
            to_Z_rec(n0, static_cast<int64_t>(static_cast<uint64_t>(i) >> 1)))
      : IntDef::succ_double(
            to_Z_rec(n0, static_cast<int64_t>(static_cast<uint64_t>(i) >> 1)));
}

Z Uint63Axioms::to_Z(int64_t i) { return to_Z_rec(size, i); }

// Baked by crane::bake: the value of crane_baked_words_73eb7cade1a4.
static_assert(crane::bake::data_model == 0x80408080402u,
              "crane::bake: baked on a host with other scalar widths");
constinit const char crane_baked_words_73eb7cade1a4_text0[] = "?=" "?" "a\\b"
    "?\?)" "?\"?" "?\?\?" "?\?/" "?\?" "a" "?\?=";
constinit const std::string_view crane_baked_words_73eb7cade1a4_text[] = {
    std::string_view(crane_baked_words_73eb7cade1a4_text0, 24)};
constinit const std::uint64_t crane_baked_words_73eb7cade1a4_words[] = {
    1, 11,    // List<std::string>: #0 to #10
    0,        // #0 Nil
    1, 2, 0,  // #1 Cons{a = "?=", l = #0}
    1, 1, 1,  // #2 Cons{a = "?", l = #1}
    1, 3, 2,  // #3 Cons{a = "a\\b", l = #2}
    1, 3, 3,  // #4 Cons{a = "?\?)", l = #3}
    1, 3, 4,  // #5 Cons{a = "?\"?", l = #4}
    1, 3, 5,  // #6 Cons{a = "?\?\?", l = #5}
    1, 3, 6,  // #7 Cons{a = "?\?/", l = #6}
    1, 2, 7,  // #8 Cons{a = "?\?", l = #7}
    1, 1, 8,  // #9 Cons{a = "a", l = #8}
    1, 3, 9,  // #10 Cons{a = "?\?=", l = #9}
    0,        // end of the nodes
    10,       // the value: #10
};
constinit const crane::bake::image crane_baked_words_73eb7cade1a4{
    crane_baked_words_73eb7cade1a4_words, 35, nullptr, 0,
    crane_baked_words_73eb7cade1a4_text, 1};
