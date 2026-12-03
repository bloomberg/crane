#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <type_traits>
#include <utility>
#include <variant>

enum class Comparison;
struct Q;

struct Datatypes {
  static Comparison CompOpp(Comparison r);
};

struct QArith_base {
  static bool Qle_bool(const Q &x, const Q &y);
};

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

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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
};

enum class Comparison { EQ, LT, GT };

/// `positive` is a datatype representing the strictly positive integers in a
/// binary way. Starting from 1 (represented by `xH`), one can add a new least
/// significant digit via `xO` (digit 0) or `xI` (digit 1). Numbers in
/// `positive` will also be denoted using a decimal notation; e.g. `6%positive`
/// will abbreviate `xO (xI xH)`.
struct Positive {
  // TYPES
  struct XI {
    std::shared_ptr<Positive> a0;
  };

  struct XO {
    std::shared_ptr<Positive> a0;
  };

  struct XH {};

  using variant_t = std::variant<XI, XO, XH>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Positive() {}

  explicit Positive(XI _v) : v_(std::move(_v)) {}

  explicit Positive(XO _v) : v_(std::move(_v)) {}

  explicit Positive(XH _v) : v_(_v) {}

  static Positive xi(crane::shared_child_slot<Positive> a0) {
    return Positive(XI{a0.take()});
  }

  static Positive xo(crane::shared_child_slot<Positive> a0) {
    return Positive(XO{a0.take()});
  }

  static Positive xh() { return Positive(XH{}); }

  // MANIPULATORS
  ~Positive() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Positive> {
      if (auto *_alt = std::get_if<XI>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<XO>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Positive> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Positive(const Positive &) = default;
  Positive &operator=(const Positive &) = default;
  Positive(Positive &&) = default;
  Positive &operator=(Positive &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// `Z` is a datatype representing the integers in a binary way. An integer is
/// either zero or a strictly positive number (coded as a `positive`) or a
/// strictly negative number (whose opposite is stored as a `positive` value).
/// Numbers in `Z` will also be denoted using a decimal notation; e.g. `(-6)%Z`
/// will abbreviate `Zneg (xO (xI xH))`.
struct Z {
  // TYPES
  struct Z0 {};

  struct Zpos {
    Positive a0;
  };

  struct Zneg {
    Positive a0;
  };

  using variant_t = std::variant<Z0, Zpos, Zneg>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Z() {}

  explicit Z(Z0 _v) : v_(_v) {}

  explicit Z(Zpos _v) : v_(std::move(_v)) {}

  explicit Z(Zneg _v) : v_(std::move(_v)) {}

  static Z z0() { return Z(Z0{}); }

  static Z zpos(Positive a0) { return Z(Zpos{std::move(a0)}); }

  static Z zneg(Positive a0) { return Z(Zneg{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Pos {
  static Positive succ(const Positive &x);
  static Positive add(const Positive &x, const Positive &y);
  static Positive add_carry(const Positive &x, const Positive &y);
  static Positive pred_double(const Positive &x);
  static Positive mul(const Positive &x, Positive y);
  static Comparison compare_cont(Comparison r, const Positive &x,
                                 const Positive &y);
  static Comparison compare(const Positive &x, const Positive &y);
  static bool eqb(const Positive &p, const Positive &q);

  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A &, A> &&
             std::is_invocable_r_v<A, F &, A &, A &>
  static A iter_op(F &&op, const Positive &p, A a) {
    if (std::holds_alternative<Positive::XI>(p.v())) {
      const auto &[p0] = std::get<Positive::XI>(p.v());
      return op(a, iter_op<A>(op, *p0, op(a, a)));
    } else if (std::holds_alternative<Positive::XO>(p.v())) {
      const auto &[p0] = std::get<Positive::XO>(p.v());
      return iter_op<A>(op, *p0, op(a, a));
    } else {
      return a;
    }
  }

  static uint64_t to_nat(const Positive &x);
};

struct BinInt {
  static Z double_(const Z &x);
  static Z succ_double(const Z &x);
  static Z pred_double(const Z &x);
  static Z pos_sub(const Positive &x, const Positive &y);
  static Z add(const Z &x, const Z &y);
  static Z opp(const Z &x);
  static Z sub(const Z &m, const Z &n);
  static Z mul(const Z &x, const Z &y);
  static Comparison compare(const Z &x, const Z &y);
  /// Boolean equality and comparisons.
  static bool leb(const Z &x, const Z &y);
  static bool ltb(const Z &x, const Z &y);
  static bool eqb(const Z &x, const Z &y);
  /// From `Z` to `nat` by rounding negative numbers to 0.
  static uint64_t to_nat(const Z &z);
  /// First, a division for positive numbers. Even if the second argument is a
  /// Z, the answer is arbitrary if it isn't a Zpos.
  static std::pair<Z, Z> pos_div_eucl(const Positive &a, const Z &b);
  /// Then the general euclidean division.
  static std::pair<Z, Z> div_eucl(const Z &a, const Z &b);
  static Z div(const Z &a, const Z &b);
  static Z modulo(const Z &a, const Z &b);
  static Z abs(const Z &z);
};

/// Rationals are pairs of `Z` and `positive` numbers.
struct Q {
  Z Qnum;
  Positive Qden;
};

struct EpochCellGlyphTraceCase {
  enum class LunarPhase { NEWMOON, FIRSTQUARTER, FULLMOON, LASTQUARTER };

  template <typename P>
  static P LunarPhase_rect(P newMoon, P firstQuarter, P fullMoon, P lastQuarter,
                           LunarPhase l) {
    switch (l) {
    case LunarPhase::NEWMOON: {
      return newMoon;
    }
    case LunarPhase::FIRSTQUARTER: {
      return firstQuarter;
    }
    case LunarPhase::FULLMOON: {
      return fullMoon;
    }
    case LunarPhase::LASTQUARTER: {
      return lastQuarter;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P LunarPhase_rec(P newMoon, P firstQuarter, P fullMoon, P lastQuarter,
                          LunarPhase l) {
    return LunarPhase_rect<P>(std::move(newMoon), std::move(firstQuarter),
                              std::move(fullMoon), std::move(lastQuarter), l);
  }

  static uint64_t phase_code(LunarPhase p);
  static LunarPhase phase_from_angle(const Z &angle_deg);
  enum class ZodiacSign {
    ARIES,
    TAURUS,
    GEMINI,
    CANCER,
    LEO,
    VIRGO,
    LIBRA,
    SCORPIO,
    SAGITTARIUS,
    CAPRICORN,
    AQUARIUS,
    PISCES
  };

  template <typename P>
  static P ZodiacSign_rect(P aries, P taurus, P gemini, P cancer, P leo,
                           P virgo, P libra, P scorpio, P sagittarius,
                           P capricorn, P aquarius, P pisces, ZodiacSign z) {
    switch (z) {
    case ZodiacSign::ARIES: {
      return aries;
    }
    case ZodiacSign::TAURUS: {
      return taurus;
    }
    case ZodiacSign::GEMINI: {
      return gemini;
    }
    case ZodiacSign::CANCER: {
      return cancer;
    }
    case ZodiacSign::LEO: {
      return leo;
    }
    case ZodiacSign::VIRGO: {
      return virgo;
    }
    case ZodiacSign::LIBRA: {
      return libra;
    }
    case ZodiacSign::SCORPIO: {
      return scorpio;
    }
    case ZodiacSign::SAGITTARIUS: {
      return sagittarius;
    }
    case ZodiacSign::CAPRICORN: {
      return capricorn;
    }
    case ZodiacSign::AQUARIUS: {
      return aquarius;
    }
    case ZodiacSign::PISCES: {
      return pisces;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P ZodiacSign_rec(P aries, P taurus, P gemini, P cancer, P leo, P virgo,
                          P libra, P scorpio, P sagittarius, P capricorn,
                          P aquarius, P pisces, ZodiacSign z) {
    return ZodiacSign_rect<P>(
        std::move(aries), std::move(taurus), std::move(gemini),
        std::move(cancer), std::move(leo), std::move(virgo), std::move(libra),
        std::move(scorpio), std::move(sagittarius), std::move(capricorn),
        std::move(aquarius), std::move(pisces), z);
  }

  static uint64_t zodiac_code(ZodiacSign z);
  static bool eclipse_possible_at_dial(const Z &dial_pos);

  struct MechanismState {
    Z crank_position;
    Z metonic_dial;
    Z saros_dial;
    Z callippic_dial;
    Z exeligmos_dial;
    Z games_dial;
    Z zodiac_position;
  };

  [[gnu::used]] static inline const MechanismState initial_state =
      MechanismState{Z::z0(), Z::z0(), Z::z0(), Z::z0(), Z::z0(), Z::z0(),
                     Z::z0()};
  [[gnu::used]] static inline const Z metonic_modulus =
      Z::zpos(Positive::xi(Positive::xi(Positive::xo(Positive::xi(
          Positive::xo(Positive::xi(Positive::xi(Positive::xh()))))))));
  [[gnu::used]] static inline const Z saros_modulus =
      Z::zpos(Positive::xi(Positive::xi(Positive::xi(Positive::xi(
          Positive::xi(Positive::xo(Positive::xi(Positive::xh()))))))));
  [[gnu::used]] static inline const Z callippic_modulus =
      Z::zpos(Positive::xo(Positive::xo(Positive::xi(
          Positive::xi(Positive::xo(Positive::xo(Positive::xh())))))));
  [[gnu::used]] static inline const Z exeligmos_modulus =
      Z::zpos(Positive::xi(Positive::xh()));
  [[gnu::used]] static inline const Z games_modulus =
      Z::zpos(Positive::xo(Positive::xo(Positive::xh())));
  [[gnu::used]] static inline const Z zodiac_modulus =
      Z::zpos(Positive::xo(Positive::xo(Positive::xo(Positive::xi(Positive::xo(
          Positive::xi(Positive::xi(Positive::xo(Positive::xh())))))))));
  static MechanismState step(const MechanismState &s);
  static MechanismState step_reverse(const MechanismState &s);
  static MechanismState step_n(uint64_t n, MechanismState s);
  static MechanismState state_at_cell(const Z &cell);
  static LunarPhase predict_moon_phase_from_state(const MechanismState &s);
  static Z predict_olympiad_year(const MechanismState &s);
  static ZodiacSign predict_zodiac_sign(const MechanismState &s);
  enum class EclipseCategory {
    EC_TOTALLUNAR,
    EC_PARTIALLUNAR,
    EC_TOTALSOLAR,
    EC_ANNULARSOLAR,
    EC_PARTIALSOLAR
  };

  template <typename P>
  static P EclipseCategory_rect(P eC_TotalLunar, P eC_PartialLunar,
                                P eC_TotalSolar, P eC_AnnularSolar,
                                P eC_PartialSolar, EclipseCategory e) {
    switch (e) {
    case EclipseCategory::EC_TOTALLUNAR: {
      return eC_TotalLunar;
    }
    case EclipseCategory::EC_PARTIALLUNAR: {
      return eC_PartialLunar;
    }
    case EclipseCategory::EC_TOTALSOLAR: {
      return eC_TotalSolar;
    }
    case EclipseCategory::EC_ANNULARSOLAR: {
      return eC_AnnularSolar;
    }
    case EclipseCategory::EC_PARTIALSOLAR: {
      return eC_PartialSolar;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P EclipseCategory_rec(P eC_TotalLunar, P eC_PartialLunar,
                               P eC_TotalSolar, P eC_AnnularSolar,
                               P eC_PartialSolar, EclipseCategory e) {
    return EclipseCategory_rect<P>(
        std::move(eC_TotalLunar), std::move(eC_PartialLunar),
        std::move(eC_TotalSolar), std::move(eC_AnnularSolar),
        std::move(eC_PartialSolar), e);
  }

  static uint64_t eclipse_category_code(EclipseCategory c);

  struct HistoricalEclipse {
    Z he_year;
    Z he_month;
    Z he_day;
    EclipseCategory he_category;
    Z he_saros_series;
    Z he_saros_member;
    Q he_magnitude;
    bool he_visible_mediterranean;
  };

  enum class DialGlyph {
    GLYPH_SIGMA,
    GLYPH_ETA,
    GLYPH_SIGMATOTAL,
    GLYPH_ETAANNULAR,
    GLYPH_EMPTY
  };

  template <typename P>
  static P DialGlyph_rect(P glyph_Sigma, P glyph_Eta, P glyph_SigmaTotal,
                          P glyph_EtaAnnular, P glyph_Empty, DialGlyph d) {
    switch (d) {
    case DialGlyph::GLYPH_SIGMA: {
      return glyph_Sigma;
    }
    case DialGlyph::GLYPH_ETA: {
      return glyph_Eta;
    }
    case DialGlyph::GLYPH_SIGMATOTAL: {
      return glyph_SigmaTotal;
    }
    case DialGlyph::GLYPH_ETAANNULAR: {
      return glyph_EtaAnnular;
    }
    case DialGlyph::GLYPH_EMPTY: {
      return glyph_Empty;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P DialGlyph_rec(P glyph_Sigma, P glyph_Eta, P glyph_SigmaTotal,
                         P glyph_EtaAnnular, P glyph_Empty, DialGlyph d) {
    return DialGlyph_rect<P>(std::move(glyph_Sigma), std::move(glyph_Eta),
                             std::move(glyph_SigmaTotal),
                             std::move(glyph_EtaAnnular),
                             std::move(glyph_Empty), d);
  }

  static uint64_t glyph_code(DialGlyph g);
  static bool category_matches_glyph(EclipseCategory cat, DialGlyph g);
  static DialGlyph glyph_at_cell(const Z &cell);
  static inline const HistoricalEclipse eclipse_may_205_bc = HistoricalEclipse{
      Z::zneg(Positive::xo(Positive::xo(Positive::xi(Positive::xi(
          Positive::xo(Positive::xo(Positive::xi(Positive::xh())))))))),
      Z::zpos(Positive::xi(Positive::xo(Positive::xh()))),
      Z::zpos(Positive::xo(Positive::xo(Positive::xi(Positive::xh())))),
      EclipseCategory::EC_TOTALLUNAR,
      Z::zpos(Positive::xo(Positive::xo(
          Positive::xi(Positive::xi(Positive::xo(Positive::xh())))))),
      Z::zpos(Positive::xo(Positive::xi(
          Positive::xo(Positive::xo(Positive::xo(Positive::xh())))))),
      Q{Z::zpos(Positive::xi(Positive::xo(Positive::xi(Positive::xo(
          Positive::xo(Positive::xi(Positive::xo(Positive::xh())))))))),
        Positive::xo(Positive::xo(Positive::xi(
            Positive::xo(Positive::xo(Positive::xi(Positive::xh()))))))},
      true};
  static inline const HistoricalEclipse eclipse_nov_205_bc = HistoricalEclipse{
      Z::zneg(Positive::xo(Positive::xo(Positive::xi(Positive::xi(
          Positive::xo(Positive::xo(Positive::xi(Positive::xh())))))))),
      Z::zpos(Positive::xi(Positive::xi(Positive::xo(Positive::xh())))),
      Z::zpos(Positive::xi(
          Positive::xi(Positive::xi(Positive::xo(Positive::xh()))))),
      EclipseCategory::EC_TOTALLUNAR,
      Z::zpos(Positive::xi(Positive::xo(
          Positive::xo(Positive::xo(Positive::xi(Positive::xh())))))),
      Z::zpos(Positive::xo(Positive::xo(
          Positive::xo(Positive::xo(Positive::xo(Positive::xh())))))),
      Q{Z::zpos(Positive::xo(Positive::xi(Positive::xi(Positive::xi(
          Positive::xo(Positive::xo(Positive::xo(Positive::xh())))))))),
        Positive::xo(Positive::xo(Positive::xi(
            Positive::xo(Positive::xo(Positive::xi(Positive::xh()))))))},
      true};
  static inline const HistoricalEclipse eclipse_may_204_bc = HistoricalEclipse{
      Z::zneg(Positive::xi(Positive::xi(Positive::xo(Positive::xi(
          Positive::xo(Positive::xo(Positive::xi(Positive::xh())))))))),
      Z::zpos(Positive::xi(Positive::xo(Positive::xh()))),
      Z::zpos(Positive::xh()), EclipseCategory::EC_PARTIALSOLAR,
      Z::zpos(Positive::xo(Positive::xo(
          Positive::xi(Positive::xi(Positive::xo(Positive::xh())))))),
      Z::zpos(Positive::xi(Positive::xi(
          Positive::xo(Positive::xo(Positive::xo(Positive::xh())))))),
      Q{Z::zpos(Positive::xo(Positive::xi(
          Positive::xo(Positive::xo(Positive::xo(Positive::xh())))))),
        Positive::xo(Positive::xo(Positive::xi(
            Positive::xo(Positive::xo(Positive::xi(Positive::xh()))))))},
      true};
  static inline const HistoricalEclipse eclipse_oct_204_bc = HistoricalEclipse{
      Z::zneg(Positive::xi(Positive::xi(Positive::xo(Positive::xi(
          Positive::xo(Positive::xo(Positive::xi(Positive::xh())))))))),
      Z::zpos(Positive::xo(Positive::xi(Positive::xo(Positive::xh())))),
      Z::zpos(Positive::xo(
          Positive::xi(Positive::xo(Positive::xi(Positive::xh()))))),
      EclipseCategory::EC_TOTALLUNAR,
      Z::zpos(Positive::xi(Positive::xi(
          Positive::xo(Positive::xi(Positive::xi(Positive::xh())))))),
      Z::zpos(Positive::xi(
          Positive::xi(Positive::xo(Positive::xi(Positive::xh()))))),
      Q{Z::zpos(Positive::xo(Positive::xo(Positive::xo(Positive::xi(
          Positive::xo(Positive::xo(Positive::xo(Positive::xh())))))))),
        Positive::xo(Positive::xo(Positive::xi(
            Positive::xo(Positive::xo(Positive::xi(Positive::xh()))))))},
      true};
  static inline const HistoricalEclipse eclipse_mar_187_bc = HistoricalEclipse{
      Z::zneg(Positive::xo(Positive::xi(Positive::xo(Positive::xi(
          Positive::xi(Positive::xi(Positive::xo(Positive::xh())))))))),
      Z::zpos(Positive::xi(Positive::xh())),
      Z::zpos(Positive::xo(Positive::xi(Positive::xi(Positive::xh())))),
      EclipseCategory::EC_TOTALLUNAR,
      Z::zpos(Positive::xo(Positive::xo(
          Positive::xi(Positive::xi(Positive::xo(Positive::xh())))))),
      Z::zpos(Positive::xi(Positive::xi(
          Positive::xo(Positive::xo(Positive::xo(Positive::xh())))))),
      Q{Z::zpos(Positive::xi(Positive::xo(Positive::xo(Positive::xo(
          Positive::xo(Positive::xi(Positive::xo(Positive::xh())))))))),
        Positive::xo(Positive::xo(Positive::xi(
            Positive::xo(Positive::xo(Positive::xi(Positive::xh()))))))},
      true};
  static inline const HistoricalEclipse eclipse_jun_178_bc = HistoricalEclipse{
      Z::zneg(Positive::xi(Positive::xo(Positive::xo(Positive::xo(
          Positive::xi(Positive::xi(Positive::xo(Positive::xh())))))))),
      Z::zpos(Positive::xo(Positive::xi(Positive::xh()))),
      Z::zpos(Positive::xi(
          Positive::xo(Positive::xi(Positive::xo(Positive::xh()))))),
      EclipseCategory::EC_TOTALLUNAR,
      Z::zpos(Positive::xo(Positive::xo(
          Positive::xo(Positive::xi(Positive::xi(Positive::xh())))))),
      Z::zpos(Positive::xo(Positive::xo(
          Positive::xi(Positive::xo(Positive::xo(Positive::xh())))))),
      Q{Z::zpos(Positive::xo(Positive::xo(Positive::xi(Positive::xi(
          Positive::xi(Positive::xo(Positive::xo(Positive::xh())))))))),
        Positive::xo(Positive::xo(Positive::xi(
            Positive::xo(Positive::xo(Positive::xi(Positive::xh()))))))},
      true};
  static inline const List<HistoricalEclipse> eclipse_database =
      List<HistoricalEclipse>::of(
          {eclipse_may_205_bc, eclipse_nov_205_bc, eclipse_may_204_bc,
           eclipse_oct_204_bc, eclipse_mar_187_bc, eclipse_jun_178_bc});
  static uint64_t count_total_lunar(const List<HistoricalEclipse> &es);
  static uint64_t count_visible_total_lunar(const List<HistoricalEclipse> &es);
  static uint64_t visible_series_checksum(const List<HistoricalEclipse> &es);
  static Z months_from_epoch(const Z &epoch_year, const Z &eclipse_year,
                             const Z &epoch_month, const Z &eclipse_month);
  static Z saros_cell(const Z &epoch_year, const Z &epoch_month,
                      const HistoricalEclipse &e);
  static Z saros_dial_at_month(const Z &start_cell, const Z &months);

  struct EpochReading {
    MechanismState reading_state;
    HistoricalEclipse reading_eclipse;
    Z reading_cell;
    DialGlyph reading_glyph;
  };

  static EpochReading
  build_epoch_reading(const Z &epoch_year, const Z &epoch_month,
                      const HistoricalEclipse &e);
  static bool reading_matches(const EpochReading &reading);
  static uint64_t reading_phase_code(const EpochReading &reading);
  static uint64_t reading_zodiac_code(const EpochReading &reading);

  struct ValidEpoch {
    Z ve_year;
    Z ve_month;
    HistoricalEclipse ve_eclipse;
  };

  static inline const ValidEpoch epoch_205_bc_valid = ValidEpoch{
      Z::zneg(Positive::xo(Positive::xo(Positive::xi(Positive::xi(
          Positive::xo(Positive::xo(Positive::xi(Positive::xh())))))))),
      Z::zpos(Positive::xi(Positive::xo(Positive::xh()))), eclipse_may_205_bc};
  static inline const EpochReading sample_epoch_reading = build_epoch_reading(
      epoch_205_bc_valid.ve_year, epoch_205_bc_valid.ve_month,
      epoch_205_bc_valid.ve_eclipse);
  static uint64_t phase_code_after_steps(uint64_t n);
  static uint64_t zodiac_code_after_steps(uint64_t n);
  static inline const uint64_t sample_total_lunar_count =
      count_total_lunar(eclipse_database);
  static inline const uint64_t sample_total_lunar_visible_count =
      count_visible_total_lunar(eclipse_database);
  static inline const uint64_t sample_visible_series_checksum =
      visible_series_checksum(eclipse_database);
  static inline const bool sample_epoch_cell_zero =
      BinInt::eqb(sample_epoch_reading.reading_cell, Z::z0());
  static inline const bool sample_epoch_glyph_match =
      reading_matches(sample_epoch_reading);
  static inline const uint64_t sample_epoch_phase_code =
      reading_phase_code(sample_epoch_reading);
  static inline const uint64_t sample_epoch_zodiac_code =
      reading_zodiac_code(sample_epoch_reading);
  static inline const bool sample_valid_epoch_visible =
      epoch_205_bc_valid.ve_eclipse.he_visible_mediterranean;
  static inline const bool sample_valid_epoch_series_44 = BinInt::eqb(
      epoch_205_bc_valid.ve_eclipse.he_saros_series,
      Z::zpos(Positive::xo(Positive::xo(
          Positive::xi(Positive::xi(Positive::xo(Positive::xh())))))));
  static inline const bool sample_valid_epoch_magnitude_ge_one =
      QArith_base::Qle_bool(Q{Z::zpos(Positive::xh()), Positive::xh()},
                            epoch_205_bc_valid.ve_eclipse.he_magnitude);
  static inline const bool sample_step_roundtrip_saros =
      BinInt::eqb(step_reverse(step(initial_state)).saros_dial, Z::z0());
  static inline const bool sample_olympiad_year_is_one_after_4 = BinInt::eqb(
      predict_olympiad_year(step_n(4, initial_state)), Z::zpos(Positive::xh()));
  static inline const bool sample_eclipse_possible_after_6 =
      eclipse_possible_at_dial(step_n(6, initial_state).saros_dial);
  static inline const bool sample_epoch_178_misaligned = !BinInt::eqb(
      saros_cell(
          Z::zneg(Positive::xo(Positive::xo(Positive::xi(Positive::xi(
              Positive::xo(Positive::xo(Positive::xi(Positive::xh())))))))),
          Z::zpos(Positive::xi(Positive::xo(Positive::xh()))),
          eclipse_jun_178_bc),
      Z::z0());
};
