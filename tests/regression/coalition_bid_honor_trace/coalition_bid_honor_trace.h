#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <type_traits>
#include <utility>
#include <variant>

struct Positive;

struct Pos {
  static Positive succ(const Positive &x);
  static Positive add(const Positive &x, const Positive &y);
  static Positive add_carry(const Positive &x, const Positive &y);
  static Positive pred_double(const Positive &x);
  static bool eqb(const Positive &p, const Positive &q);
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

  /// find whether a boolean function can be satisfied by an elements of the
  /// list.
  template <typename F>
    requires std::is_invocable_r_v<bool, F &, A &>
  bool existsb(F &&f) const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_existsb {
      A a;
    };

    using _frame = std::variant<_call, _after_existsb>;
    bool _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = false;
        } else {
          const auto &[a, l0] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_existsb{a});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [a] = std::move(std::get<_after_existsb>(_popped));
        _stack.pop_back();
        _result = f(a) || _result;
      }
    }
    return _result;
  }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, A &, T1 &&>
  T1 fold_right(F &&f, T1 a0) const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_fold_right {
      A b;
    };

    using _frame = std::variant<_call, _after_fold_right>;
    T1 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_fold_right{b});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [b] = std::move(std::get<_after_fold_right>(_popped));
        _stack.pop_back();
        _result = f(b, std::move(_result));
      }
    }
    return _result;
  }

  /// `flat_map`.
  template <typename T1, typename F>
    requires std::is_invocable_r_v<List<T1>, F &, A &>
  List<T1> flat_map(F &&f) const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_flat_map {
      A x;
    };

    using _frame = std::variant<_call, _after_flat_map>;
    List<T1> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = List<T1>::nil();
        } else {
          const auto &[x, l0] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_flat_map{x});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_flat_map>(_popped));
        _stack.pop_back();
        _result = f(x).app(std::move(_result));
      }
    }
    return _result;
  }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &>
  List<T1> map(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      auto _cell = typename List<T1>::Cons(f(a), nullptr);
      List<T1> &_node =
          _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
      cur = l0.get();
    }
    auto _value = List<T1>::nil();
    (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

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

struct ListDef {
  template <typename A> static A nth(uint64_t n, const List<A> &l, A default_);
};

struct BinInt {
  static Z double_(const Z &x);
  static Z succ_double(const Z &x);
  static Z pred_double(const Z &x);
  static Z pos_sub(const Positive &x, const Positive &y);
  static Z add(const Z &x, const Z &y);
  static bool eqb(const Z &x, const Z &y);
};

struct CoalitionBidHonorTraceCase {
  enum class Clan { CLANWOLF, CLANJADEFALCON, CLANGHOSTBEAR };

  template <typename P>
  static P Clan_rect(P clanWolf, P clanJadeFalcon, P clanGhostBear, Clan c) {
    switch (c) {
    case Clan::CLANWOLF: {
      return clanWolf;
    }
    case Clan::CLANJADEFALCON: {
      return clanJadeFalcon;
    }
    case Clan::CLANGHOSTBEAR: {
      return clanGhostBear;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P Clan_rec(P clanWolf, P clanJadeFalcon, P clanGhostBear, Clan c) {
    return Clan_rect<P>(std::move(clanWolf), std::move(clanJadeFalcon),
                        std::move(clanGhostBear), c);
  }

  static bool clan_eq_dec(Clan c1, Clan c2);
  static bool clan_eqb(Clan c1, Clan c2);
  enum class Rank { WARRIOR, STARCAPTAIN, STARCOLONEL };

  template <typename P>
  static P Rank_rect(P warrior, P starCaptain, P starColonel, Rank r) {
    switch (r) {
    case Rank::WARRIOR: {
      return warrior;
    }
    case Rank::STARCAPTAIN: {
      return starCaptain;
    }
    case Rank::STARCOLONEL: {
      return starColonel;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P Rank_rec(P warrior, P starCaptain, P starColonel, Rank r) {
    return Rank_rect<P>(std::move(warrior), std::move(starCaptain),
                        std::move(starColonel), r);
  }

  static uint64_t rank_to_nat(Rank r);
  static bool rank_le(Rank r1, Rank r2);

  struct Commander {
    uint64_t cmd_id;
    Clan cmd_clan;
    Rank cmd_rank;
    bool cmd_bloodnamed;
  };

  static bool may_issue_batchall(const Commander &c);
  enum class UnitClass { OMNIMECH, BATTLEMECH, ELEMENTAL };

  template <typename P>
  static P UnitClass_rect(P omniMech, P battleMech, P elemental, UnitClass u) {
    switch (u) {
    case UnitClass::OMNIMECH: {
      return omniMech;
    }
    case UnitClass::BATTLEMECH: {
      return battleMech;
    }
    case UnitClass::ELEMENTAL: {
      return elemental;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P UnitClass_rec(P omniMech, P battleMech, P elemental, UnitClass u) {
    return UnitClass_rect<P>(std::move(omniMech), std::move(battleMech),
                             std::move(elemental), u);
  }

  enum class WeightClass { LIGHT, HEAVY, ASSAULT };

  template <typename P>
  static P WeightClass_rect(P light, P heavy, P assault, WeightClass w) {
    switch (w) {
    case WeightClass::LIGHT: {
      return light;
    }
    case WeightClass::HEAVY: {
      return heavy;
    }
    case WeightClass::ASSAULT: {
      return assault;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P WeightClass_rec(P light, P heavy, P assault, WeightClass w) {
    return WeightClass_rect<P>(std::move(light), std::move(heavy),
                               std::move(assault), w);
  }

  static uint64_t weight_class_value(WeightClass w);
  static uint64_t unit_class_bonus(UnitClass c);

  struct Unit {
    uint64_t unit_id;
    UnitClass unit_class;
    WeightClass unit_weight;
    uint64_t unit_tonnage;
    uint64_t unit_gunnery;
    uint64_t unit_piloting;
    bool unit_is_elite;
    bool unit_is_clan;
  };

  static uint64_t unit_skill(const Unit &u);
  static uint64_t skill_bv_multiplier_num(uint64_t skill);
  static uint64_t unit_base_bv(const Unit &u);
  static uint64_t unit_tech_bv(const Unit &u);
  static uint64_t unit_battle_value(const Unit &u);
  static uint64_t unit_effective_combat_rating(const Unit &u);
  using Force = List<Unit>;

  struct ForceMetrics {
    uint64_t fm_count;
    uint64_t fm_tonnage;
    uint64_t fm_elite_count;
    uint64_t fm_clan_count;
    uint64_t fm_total_bv;
    uint64_t fm_total_ecr;
  };

  [[gnu::used]] static inline const ForceMetrics empty_metrics =
      ForceMetrics{0, 0, 0, 0, 0, 0};
  static ForceMetrics unit_to_metrics(const Unit &u);
  static ForceMetrics metrics_add(const ForceMetrics &m1,
                                  const ForceMetrics &m2);
  static ForceMetrics force_metrics(const List<Unit> &f);
  static bool metrics_total_lt(const ForceMetrics &m1, const ForceMetrics &m2);
  enum class Side { ATTACKER, DEFENDER };

  template <typename P> static P Side_rect(P attacker, P defender, Side s) {
    switch (s) {
    case Side::ATTACKER: {
      return attacker;
    }
    case Side::DEFENDER: {
      return defender;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P Side_rec(P attacker, P defender, Side s) {
    return Side_rect<P>(std::move(attacker), std::move(defender), s);
  }

  struct CoalitionMember {
    Clan cm_clan;
    Commander cm_commander;
    Force cm_force;
  };

  using Coalition = List<CoalitionMember>;
  static Force coalition_force(const List<CoalitionMember> &c);
  static ForceMetrics coalition_metrics(const List<CoalitionMember> &c);
  static bool coalition_contains_clan(const List<CoalitionMember> &c,
                                      Clan clan);
  static uint64_t coalition_tonnage(const List<CoalitionMember> &c);

  struct CoalitionMemberBid {
    uint64_t cmb_member_index;
    Force cmb_new_force;
    Side cmb_side;
  };

  static Coalition
  update_coalition_force(const List<CoalitionMember> &c, uint64_t idx,
                         const List<Unit> &new_force);

  struct ForceBid {
    Force bid_force;
    Side bid_side;
    Commander bid_commander;
  };

  static ForceMetrics bid_metrics(const ForceBid &b);
  static std::optional<Commander>
  coalition_lead_commander(const List<CoalitionMember> &c);
  static std::optional<ForceBid>
  coalition_to_bid(const List<CoalitionMember> &c, Side side);
  static Coalition apply_coalition_member_bid(const List<CoalitionMember> &c,
                                              const CoalitionMemberBid &cbid);
  static bool valid_coalition_member_bid_b(const List<CoalitionMember> &c,
                                           const CoalitionMemberBid &cbid);
  enum class TrialType { TRIALOFPOSSESSION, TRIALOFANNIHILATION };

  template <typename P>
  static P TrialType_rect(P trialOfPossession, P trialOfAnnihilation,
                          TrialType t) {
    switch (t) {
    case TrialType::TRIALOFPOSSESSION: {
      return trialOfPossession;
    }
    case TrialType::TRIALOFANNIHILATION: {
      return trialOfAnnihilation;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P TrialType_rec(P trialOfPossession, P trialOfAnnihilation,
                         TrialType t) {
    return TrialType_rect<P>(std::move(trialOfPossession),
                             std::move(trialOfAnnihilation), t);
  }

  struct Prize {
    // TYPES
    struct PrizeHonor {};

    struct PrizeEnclave {
      uint64_t enclave_id;
    };

    using variant_t = std::variant<PrizeHonor, PrizeEnclave>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    Prize() {}

    explicit Prize(PrizeHonor _v) : v_(_v) {}

    explicit Prize(PrizeEnclave _v) : v_(std::move(_v)) {}

    static Prize prizehonor() { return Prize(PrizeHonor{}); }

    static Prize prizeenclave(uint64_t enclave_id) {
      return Prize(PrizeEnclave{enclave_id});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F>
    P Prize_rec(P prizeHonor, F &&prizeEnclave) const {
      return this->template Prize_rect<P>(std::move(prizeHonor), prizeEnclave);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P Prize_rect(P prizeHonor, F &&prizeEnclave) const {
      if (std::holds_alternative<PrizeHonor>(this->v())) {
        return prizeHonor;
      }
      const auto &[enclave_id] = std::get<PrizeEnclave>(this->v());
      return prizeEnclave(enclave_id);
    }
  };

  struct Location {
    // TYPES
    struct LocPlanetSurface {
      uint64_t world_id;
      uint64_t region_id;
    };

    struct LocEnclave {
      uint64_t enclave_id;
    };

    using variant_t = std::variant<LocPlanetSurface, LocEnclave>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    Location() {}

    explicit Location(LocPlanetSurface _v) : v_(std::move(_v)) {}

    explicit Location(LocEnclave _v) : v_(std::move(_v)) {}

    static Location locplanetsurface(uint64_t world_id, uint64_t region_id) {
      return Location(LocPlanetSurface{world_id, region_id});
    }

    static Location locenclave(uint64_t enclave_id) {
      return Location(LocEnclave{enclave_id});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F, typename G>
    P Location_rec(F &&locPlanetSurface, G &&locEnclave) const {
      return this->template Location_rect<P>(locPlanetSurface, locEnclave);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &,
                                     const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &>
    P Location_rect(F &&locPlanetSurface, G &&locEnclave) const {
      if (std::holds_alternative<LocPlanetSurface>(this->v())) {
        const auto &[world_id, region_id] =
            std::get<LocPlanetSurface>(this->v());
        return locPlanetSurface(world_id, region_id);
      } else {
        const auto &[enclave_id] = std::get<LocEnclave>(this->v());
        return locEnclave(enclave_id);
      }
    }
  };

  struct BattleContext {
    bool ctx_hegira_allowed;
    bool ctx_circle_present;
  };

  static inline const BattleContext standard_possession_context =
      BattleContext{true, false};

  struct BatchallChallenge {
    Commander chal_challenger;
    Clan chal_clan;
    Prize chal_prize;
    Force chal_initial_force;
    Location chal_location;
    TrialType chal_trial_type;
    BattleContext chal_context;
  };

  struct BatchallResponse {
    Commander resp_defender;
    Clan resp_clan;
    Force resp_force;
  };

  struct RefusalReason {
    // TYPES
    struct RefusalInsufficientRank {};

    struct RefusalOther {
      uint64_t note;
    };

    using variant_t = std::variant<RefusalInsufficientRank, RefusalOther>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    RefusalReason() {}

    explicit RefusalReason(RefusalInsufficientRank _v) : v_(_v) {}

    explicit RefusalReason(RefusalOther _v) : v_(std::move(_v)) {}

    static RefusalReason refusalinsufficientrank() {
      return RefusalReason(RefusalInsufficientRank{});
    }

    static RefusalReason refusalother(uint64_t note) {
      return RefusalReason(RefusalOther{note});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F>
    P RefusalReason_rec(P refusalInsufficientRank, F &&refusalOther) const {
      return this->template RefusalReason_rect<P>(
          std::move(refusalInsufficientRank), refusalOther);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P RefusalReason_rect(P refusalInsufficientRank, F &&refusalOther) const {
      if (std::holds_alternative<RefusalInsufficientRank>(this->v())) {
        return refusalInsufficientRank;
      }
      const auto &[note] = std::get<RefusalOther>(this->v());
      return refusalOther(note);
    }
  };

  struct ProtocolAction {
    // TYPES
    struct ActChallenge {
      BatchallChallenge chal;
    };

    struct ActRespond {
      BatchallResponse resp;
    };

    struct ActRefuse {
      RefusalReason reason;
    };

    struct ActBid {
      ForceBid bid;
    };

    struct ActCoalitionBid {
      CoalitionMemberBid cbid;
    };

    struct ActPass {
      Side side;
    };

    struct ActClose {};

    struct ActWithdraw {
      Side side;
    };

    struct ActBreakBid {
      Side side;
    };

    using variant_t = std::variant<ActChallenge, ActRespond, ActRefuse, ActBid,
                                   ActCoalitionBid, ActPass, ActClose,
                                   ActWithdraw, ActBreakBid>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ProtocolAction() {}

    explicit ProtocolAction(ActChallenge _v) : v_(std::move(_v)) {}

    explicit ProtocolAction(ActRespond _v) : v_(std::move(_v)) {}

    explicit ProtocolAction(ActRefuse _v) : v_(std::move(_v)) {}

    explicit ProtocolAction(ActBid _v) : v_(std::move(_v)) {}

    explicit ProtocolAction(ActCoalitionBid _v) : v_(std::move(_v)) {}

    explicit ProtocolAction(ActPass _v) : v_(std::move(_v)) {}

    explicit ProtocolAction(ActClose _v) : v_(_v) {}

    explicit ProtocolAction(ActWithdraw _v) : v_(std::move(_v)) {}

    explicit ProtocolAction(ActBreakBid _v) : v_(std::move(_v)) {}

    static ProtocolAction actchallenge(BatchallChallenge chal) {
      return ProtocolAction(ActChallenge{std::move(chal)});
    }

    static ProtocolAction actrespond(BatchallResponse resp) {
      return ProtocolAction(ActRespond{std::move(resp)});
    }

    static ProtocolAction actrefuse(RefusalReason reason) {
      return ProtocolAction(ActRefuse{std::move(reason)});
    }

    static ProtocolAction actbid(ForceBid bid) {
      return ProtocolAction(ActBid{std::move(bid)});
    }

    static ProtocolAction actcoalitionbid(CoalitionMemberBid cbid) {
      return ProtocolAction(ActCoalitionBid{std::move(cbid)});
    }

    static ProtocolAction actpass(Side side) {
      return ProtocolAction(ActPass{side});
    }

    static ProtocolAction actclose() { return ProtocolAction(ActClose{}); }

    static ProtocolAction actwithdraw(Side side) {
      return ProtocolAction(ActWithdraw{side});
    }

    static ProtocolAction actbreakbid(Side side) {
      return ProtocolAction(ActBreakBid{side});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G, typename H, typename I,
            typename J, typename K, typename L, typename M>
    requires std::is_invocable_r_v<P, F &, const BatchallChallenge &> &&
             std::is_invocable_r_v<P, G &, const BatchallResponse &> &&
             std::is_invocable_r_v<P, H &, const RefusalReason &> &&
             std::is_invocable_r_v<P, I &, const ForceBid &> &&
             std::is_invocable_r_v<P, J &, const CoalitionMemberBid &> &&
             std::is_invocable_r_v<P, K &, const Side &> &&
             std::is_invocable_r_v<P, L &, const Side &> &&
             std::is_invocable_r_v<P, M &, const Side &>
  static P ProtocolAction_rect(F &&actChallenge, G &&actRespond, H &&actRefuse,
                               I &&actBid, J &&actCoalitionBid, K &&actPass,
                               P actClose, L &&actWithdraw, M &&actBreakBid,
                               const ProtocolAction &p) {
    if (std::holds_alternative<ProtocolAction::ActChallenge>(p.v())) {
      const auto &[chal] = std::get<ProtocolAction::ActChallenge>(p.v());
      return actChallenge(chal);
    } else if (std::holds_alternative<ProtocolAction::ActRespond>(p.v())) {
      const auto &[resp] = std::get<ProtocolAction::ActRespond>(p.v());
      return actRespond(resp);
    } else if (std::holds_alternative<ProtocolAction::ActRefuse>(p.v())) {
      const auto &[reason] = std::get<ProtocolAction::ActRefuse>(p.v());
      return actRefuse(reason);
    } else if (std::holds_alternative<ProtocolAction::ActBid>(p.v())) {
      const auto &[bid] = std::get<ProtocolAction::ActBid>(p.v());
      return actBid(bid);
    } else if (std::holds_alternative<ProtocolAction::ActCoalitionBid>(p.v())) {
      const auto &[cbid] = std::get<ProtocolAction::ActCoalitionBid>(p.v());
      return actCoalitionBid(cbid);
    } else if (std::holds_alternative<ProtocolAction::ActPass>(p.v())) {
      const auto &[side] = std::get<ProtocolAction::ActPass>(p.v());
      return actPass(side);
    } else if (std::holds_alternative<ProtocolAction::ActClose>(p.v())) {
      return actClose;
    } else if (std::holds_alternative<ProtocolAction::ActWithdraw>(p.v())) {
      const auto &[side] = std::get<ProtocolAction::ActWithdraw>(p.v());
      return actWithdraw(side);
    } else {
      const auto &[side] = std::get<ProtocolAction::ActBreakBid>(p.v());
      return actBreakBid(side);
    }
  }

  template <typename P, typename F, typename G, typename H, typename I,
            typename J, typename K, typename L, typename M>
  static P ProtocolAction_rec(F &&actChallenge, G &&actRespond, H &&actRefuse,
                              I &&actBid, J &&actCoalitionBid, K &&actPass,
                              P actClose, L &&actWithdraw, M &&actBreakBid,
                              const ProtocolAction &p) {
    return ProtocolAction_rect<P>(actChallenge, actRespond, actRefuse, actBid,
                                  actCoalitionBid, actPass, std::move(actClose),
                                  actWithdraw, actBreakBid, p);
  }

  enum class ReadyStatus {
    NEITHERREADY,
    ATTACKERREADY,
    DEFENDERREADY,
    BOTHREADY
  };

  template <typename P>
  static P ReadyStatus_rect(P neitherReady, P attackerReady, P defenderReady,
                            P bothReady, ReadyStatus r) {
    switch (r) {
    case ReadyStatus::NEITHERREADY: {
      return neitherReady;
    }
    case ReadyStatus::ATTACKERREADY: {
      return attackerReady;
    }
    case ReadyStatus::DEFENDERREADY: {
      return defenderReady;
    }
    case ReadyStatus::BOTHREADY: {
      return bothReady;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P ReadyStatus_rec(P neitherReady, P attackerReady, P defenderReady,
                           P bothReady, ReadyStatus r) {
    return ReadyStatus_rect<P>(
        std::move(neitherReady), std::move(attackerReady),
        std::move(defenderReady), std::move(bothReady), r);
  }

  static bool is_ready(ReadyStatus rs, Side side);
  static ReadyStatus set_ready(ReadyStatus rs, Side side);
  static ReadyStatus clear_ready(ReadyStatus rs, Side side);
  using CoalitionState = std::optional<Coalition>;
  static Force
  coalition_state_force(const std::optional<List<CoalitionMember>> &cs,
                        List<Unit> fallback);

  struct BatchallPhase {
    // TYPES
    struct PhaseIdle {};

    struct PhaseChallenged {
      BatchallChallenge challenge;
    };

    struct PhaseResponded {
      BatchallChallenge challenge;
      BatchallResponse response;
    };

    struct PhaseBidding {
      BatchallChallenge challenge;
      BatchallResponse response;
      ForceBid attacker_bid;
      ForceBid defender_bid;
      CoalitionState attacker_coalition;
      CoalitionState defender_coalition;
      List<ForceBid> bid_history;
      ReadyStatus ready;
    };

    struct PhaseAgreed {
      BatchallChallenge challenge;
      BatchallResponse response;
      ForceBid final_attacker;
      ForceBid final_defender;
    };

    struct PhaseRefused {
      BatchallChallenge challenge;
      RefusalReason reason;
    };

    struct PhaseAborted {
      ProtocolAction reason;
    };

    using variant_t =
        std::variant<PhaseIdle, PhaseChallenged, PhaseResponded, PhaseBidding,
                     PhaseAgreed, PhaseRefused, PhaseAborted>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    BatchallPhase() {}

    explicit BatchallPhase(PhaseIdle _v) : v_(_v) {}

    explicit BatchallPhase(PhaseChallenged _v) : v_(std::move(_v)) {}

    explicit BatchallPhase(PhaseResponded _v) : v_(std::move(_v)) {}

    explicit BatchallPhase(PhaseBidding _v) : v_(std::move(_v)) {}

    explicit BatchallPhase(PhaseAgreed _v) : v_(std::move(_v)) {}

    explicit BatchallPhase(PhaseRefused _v) : v_(std::move(_v)) {}

    explicit BatchallPhase(PhaseAborted _v) : v_(std::move(_v)) {}

    static BatchallPhase phaseidle() { return BatchallPhase(PhaseIdle{}); }

    static BatchallPhase phasechallenged(BatchallChallenge challenge) {
      return BatchallPhase(PhaseChallenged{std::move(challenge)});
    }

    static BatchallPhase phaseresponded(BatchallChallenge challenge,
                                        BatchallResponse response) {
      return BatchallPhase(
          PhaseResponded{std::move(challenge), std::move(response)});
    }

    static BatchallPhase
    phasebidding(BatchallChallenge challenge, BatchallResponse response,
                 ForceBid attacker_bid, ForceBid defender_bid,
                 CoalitionState attacker_coalition,
                 CoalitionState defender_coalition, List<ForceBid> bid_history,
                 ReadyStatus ready) {
      return BatchallPhase(PhaseBidding{
          std::move(challenge), std::move(response), std::move(attacker_bid),
          std::move(defender_bid), std::move(attacker_coalition),
          std::move(defender_coalition), std::move(bid_history), ready});
    }

    static BatchallPhase
    phaseagreed(BatchallChallenge challenge, BatchallResponse response,
                ForceBid final_attacker, ForceBid final_defender) {
      return BatchallPhase(
          PhaseAgreed{std::move(challenge), std::move(response),
                      std::move(final_attacker), std::move(final_defender)});
    }

    static BatchallPhase phaserefused(BatchallChallenge challenge,
                                      RefusalReason reason) {
      return BatchallPhase(
          PhaseRefused{std::move(challenge), std::move(reason)});
    }

    static BatchallPhase phaseaborted(ProtocolAction reason) {
      return BatchallPhase(PhaseAborted{std::move(reason)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    std::optional<Commander>
    action_actor_in_phase(const ProtocolAction &action) const {
      if (std::holds_alternative<ProtocolAction::ActChallenge>(action.v())) {
        const auto &[chal] = std::get<ProtocolAction::ActChallenge>(action.v());
        return std::make_optional<Commander>(chal.chal_challenger);
      } else if (std::holds_alternative<ProtocolAction::ActRespond>(action.v())) {
        const auto &[resp] = std::get<ProtocolAction::ActRespond>(action.v());
        return std::make_optional<Commander>(resp.resp_defender);
      } else if (std::holds_alternative<ProtocolAction::ActBid>(action.v())) {
        const auto &[bid] = std::get<ProtocolAction::ActBid>(action.v());
        return std::make_optional<Commander>(bid.bid_commander);
      } else if (
                     std::holds_alternative<ProtocolAction::ActWithdraw>(
                         action.v())) {
        const auto &[side] = std::get<ProtocolAction::ActWithdraw>(action.v());
        return this->get_side_commander(side);
      } else if (
                     std::holds_alternative<ProtocolAction::ActBreakBid>(
                         action.v())) {
        const auto &[side] = std::get<ProtocolAction::ActBreakBid>(action.v());
        return this->get_side_commander(side);
      } else {
        return std::optional<Commander>();
      }
    }

    std::optional<Commander> get_side_commander(Side side) const {
      if (std::holds_alternative<PhaseBidding>(this->v())) {
        const auto &[_, _, atk, def, _, _, _, _] =
            std::get<PhaseBidding>(this->v());
        switch (side) {
        case Side::ATTACKER: {
          return std::make_optional<Commander>(atk.bid_commander);
        }
        case Side::DEFENDER: {
          return std::make_optional<Commander>(def.bid_commander);
        }
        default:
          std::unreachable();
        }
      } else {
        return std::optional<Commander>();
      }
    }

    uint64_t get_bidding_measure() const {
      if (std::holds_alternative<PhaseBidding>(this->v())) {
        const auto &[_, _, atk, def, _, _, _, ready] =
            std::get<PhaseBidding>(this->v());
        return bid_metrics(atk).fm_total_ecr + bid_metrics(def).fm_total_ecr +
               [&]() {
                 switch (ready) {
                 case ReadyStatus::NEITHERREADY: {
                   return UINT64_C(2);
                 }
                 case ReadyStatus::BOTHREADY: {
                   return UINT64_C(0);
                 }
                 default: {
                   return UINT64_C(1);
                 }
                 }
               }();
      } else {
        return 0;
      }
    }

    uint64_t phase_depth() const {
      if (std::holds_alternative<PhaseIdle>(this->v())) {
        return 4;
      } else if (std::holds_alternative<PhaseChallenged>(this->v())) {
        return 3;
      } else if (std::holds_alternative<PhaseResponded>(this->v())) {
        return 2;
      } else if (std::holds_alternative<PhaseBidding>(this->v())) {
        return 1;
      } else {
        return 0;
      }
    }

    bool is_bidding() const {
      if (std::holds_alternative<PhaseBidding>(this->v())) {
        return true;
      } else {
        return false;
      }
    }

    bool is_terminal() const {
      if (std::holds_alternative<PhaseAgreed>(this->v())) {
        return true;
      } else if (std::holds_alternative<PhaseRefused>(this->v())) {
        return true;
      } else if (std::holds_alternative<PhaseAborted>(this->v())) {
        return true;
      } else {
        return false;
      }
    }
  };

  template <typename P, typename F, typename G, typename H, typename I,
            typename J, typename K>
    requires std::is_invocable_r_v<P, F &, const BatchallChallenge &> &&
             std::is_invocable_r_v<P, G &, const BatchallChallenge &,
                                   const BatchallResponse &> &&
             std::is_invocable_r_v<P, H &, const BatchallChallenge &,
                                   const BatchallResponse &, const ForceBid &,
                                   const ForceBid &,
                                   const std::optional<List<CoalitionMember>> &,
                                   const std::optional<List<CoalitionMember>> &,
                                   const List<ForceBid> &,
                                   const ReadyStatus &> &&
             std::is_invocable_r_v<P, I &, const BatchallChallenge &,
                                   const BatchallResponse &, const ForceBid &,
                                   const ForceBid &> &&
             std::is_invocable_r_v<P, J &, const BatchallChallenge &,
                                   const RefusalReason &> &&
             std::is_invocable_r_v<P, K &, const ProtocolAction &>
  static P BatchallPhase_rect(P phaseIdle, F &&phaseChallenged,
                              G &&phaseResponded, H &&phaseBidding,
                              I &&phaseAgreed, J &&phaseRefused,
                              K &&phaseAborted, const BatchallPhase &b) {
    if (std::holds_alternative<BatchallPhase::PhaseIdle>(b.v())) {
      return phaseIdle;
    } else if (std::holds_alternative<BatchallPhase::PhaseChallenged>(b.v())) {
      const auto &[challenge] = std::get<BatchallPhase::PhaseChallenged>(b.v());
      return phaseChallenged(challenge);
    } else if (std::holds_alternative<BatchallPhase::PhaseResponded>(b.v())) {
      const auto &[challenge, response] =
          std::get<BatchallPhase::PhaseResponded>(b.v());
      return phaseResponded(challenge, response);
    } else if (std::holds_alternative<BatchallPhase::PhaseBidding>(b.v())) {
      const auto &[challenge, response, attacker_bid, defender_bid,
                   attacker_coalition0, defender_coalition0, bid_history,
                   ready] = std::get<BatchallPhase::PhaseBidding>(b.v());
      return phaseBidding(challenge, response, attacker_bid, defender_bid,
                          attacker_coalition0, defender_coalition0, bid_history,
                          ready);
    } else if (std::holds_alternative<BatchallPhase::PhaseAgreed>(b.v())) {
      const auto &[challenge, response, final_attacker, final_defender] =
          std::get<BatchallPhase::PhaseAgreed>(b.v());
      return phaseAgreed(challenge, response, final_attacker, final_defender);
    } else if (std::holds_alternative<BatchallPhase::PhaseRefused>(b.v())) {
      const auto &[challenge, reason] =
          std::get<BatchallPhase::PhaseRefused>(b.v());
      return phaseRefused(challenge, reason);
    } else {
      const auto &[reason] = std::get<BatchallPhase::PhaseAborted>(b.v());
      return phaseAborted(reason);
    }
  }

  template <typename P, typename F, typename G, typename H, typename I,
            typename J, typename K>
  static P BatchallPhase_rec(P phaseIdle, F &&phaseChallenged,
                             G &&phaseResponded, H &&phaseBidding,
                             I &&phaseAgreed, J &&phaseRefused,
                             K &&phaseAborted, const BatchallPhase &b) {
    return BatchallPhase_rect<P>(std::move(phaseIdle), phaseChallenged,
                                 phaseResponded, phaseBidding, phaseAgreed,
                                 phaseRefused, phaseAborted, b);
  }

  using Honor = Z;
  using HonorEntry = std::pair<uint64_t, Honor>;
  using HonorLedger = List<HonorEntry>;
  static Honor ledger_lookup(const List<std::pair<uint64_t, Z>> &ledger,
                             uint64_t warrior_id);
  static HonorLedger
  ledger_update_by_id(const List<std::pair<uint64_t, Z>> &ledger,
                      uint64_t warrior_id, const Z &new_honor);
  static HonorLedger update_honor(const List<std::pair<uint64_t, Z>> &ledger,
                                  const Commander &actor, const Z &delta);
  static Honor refusal_honor_delta(const RefusalReason &r);
  static Honor protocol_honor_delta(const ProtocolAction &action);

  struct BatchallState {
    BatchallPhase bs_phase;
    HonorLedger bs_honor;
  };

  static inline const HonorLedger empty_ledger =
      List<std::pair<uint64_t, Z>>::nil();
  static inline const BatchallState initial_state =
      BatchallState{BatchallPhase::phaseidle(), empty_ledger};
  static HonorLedger apply_action_honor(const BatchallState &state,
                                        const ProtocolAction &action);
  static inline const Commander malthus =
      Commander{1, Clan::CLANJADEFALCON, Rank::STARCOLONEL, true};
  static inline const Commander radick =
      Commander{2, Clan::CLANWOLF, Rank::STARCAPTAIN, true};
  static inline const Commander bear_ally =
      Commander{3, Clan::CLANGHOSTBEAR, Rank::STARCAPTAIN, false};
  static inline const Unit timberwolf =
      Unit{101, UnitClass::OMNIMECH, WeightClass::HEAVY, 75, 2, 3, true, true};
  static inline const Unit direwolf = Unit{
      102, UnitClass::OMNIMECH, WeightClass::ASSAULT, 100, 2, 3, true, true};
  static inline const Unit summoner =
      Unit{103, UnitClass::OMNIMECH, WeightClass::HEAVY, 70, 3, 4, false, true};
  static inline const Unit mad_dog =
      Unit{104, UnitClass::OMNIMECH, WeightClass::HEAVY, 60, 3, 4, false, true};
  static inline const Unit elementals =
      Unit{105, UnitClass::ELEMENTAL, WeightClass::LIGHT, 5, 3, 4, false, true};
  static inline const Force falcon_trinary =
      List<Unit>::of({direwolf, timberwolf, summoner, mad_dog});
  static inline const Force wolf_binary = List<Unit>::cons(
      timberwolf, List<Unit>::cons(summoner, List<Unit>::nil()));
  static inline const Force bear_support = List<Unit>::cons(
      elementals, List<Unit>::cons(elementals, List<Unit>::nil()));
  static inline const Coalition attacker_coalition =
      List<CoalitionMember>::cons(
          CoalitionMember{Clan::CLANJADEFALCON, malthus, falcon_trinary},
          List<CoalitionMember>::cons(
              CoalitionMember{Clan::CLANGHOSTBEAR, bear_ally, bear_support},
              List<CoalitionMember>::nil()));
  static inline const Coalition defender_coalition =
      List<CoalitionMember>::cons(
          CoalitionMember{Clan::CLANWOLF, radick, wolf_binary},
          List<CoalitionMember>::nil());
  static inline const BatchallChallenge sample_challenge = BatchallChallenge{
      malthus, Clan::CLANJADEFALCON, Prize::prizeenclave(42),
      coalition_force(attacker_coalition), Location::locplanetsurface(7, 3),
      TrialType::TRIALOFPOSSESSION, standard_possession_context};
  static inline const BatchallResponse sample_response = BatchallResponse{
      radick, Clan::CLANWOLF, coalition_force(defender_coalition)};
  static inline const ForceBid sample_attacker_bid = []() -> ForceBid {
    auto _cs = coalition_to_bid(attacker_coalition, Side::ATTACKER);
    if (_cs.has_value()) {
      const ForceBid &bid = *_cs;
      return bid;
    } else {
      return ForceBid{List<Unit>::nil(), Side::ATTACKER, malthus};
    }
  }();
  static inline const ForceBid sample_defender_bid = []() -> ForceBid {
    auto _cs = coalition_to_bid(defender_coalition, Side::DEFENDER);
    if (_cs.has_value()) {
      const ForceBid &bid = *_cs;
      return bid;
    } else {
      return ForceBid{List<Unit>::nil(), Side::DEFENDER, radick};
    }
  }();
  static inline const Force reduced_support_force =
      List<Unit>::cons(elementals, List<Unit>::nil());
  static inline const CoalitionMemberBid sample_coalition_member_bid =
      CoalitionMemberBid{1, reduced_support_force, Side::ATTACKER};
  static inline const Coalition updated_attacker_coalition =
      apply_coalition_member_bid(attacker_coalition,
                                 sample_coalition_member_bid);
  static inline const ForceBid updated_attacker_bid = []() -> ForceBid {
    auto _cs = coalition_to_bid(updated_attacker_coalition, Side::ATTACKER);
    if (_cs.has_value()) {
      const ForceBid &bid = *_cs;
      return bid;
    } else {
      return sample_attacker_bid;
    }
  }();
  static inline const BatchallPhase phase_after_initial_bid =
      BatchallPhase::phasebidding(
          sample_challenge, sample_response, sample_attacker_bid,
          sample_defender_bid,
          std::make_optional<List<CoalitionMember>>(attacker_coalition),
          std::make_optional<List<CoalitionMember>>(defender_coalition),
          List<ForceBid>::nil(), ReadyStatus::NEITHERREADY);
  static inline const BatchallPhase phase_after_attacker_pass =
      BatchallPhase::phasebidding(
          sample_challenge, sample_response, sample_attacker_bid,
          sample_defender_bid,
          std::make_optional<List<CoalitionMember>>(attacker_coalition),
          std::make_optional<List<CoalitionMember>>(defender_coalition),
          List<ForceBid>::nil(), ReadyStatus::ATTACKERREADY);
  static inline const BatchallPhase phase_after_coalition_bid =
      BatchallPhase::phasebidding(
          sample_challenge, sample_response, updated_attacker_bid,
          sample_defender_bid,
          std::make_optional<List<CoalitionMember>>(updated_attacker_coalition),
          std::make_optional<List<CoalitionMember>>(defender_coalition),
          List<ForceBid>::cons(sample_attacker_bid, List<ForceBid>::nil()),
          ReadyStatus::NEITHERREADY);
  static inline const BatchallPhase phase_agreed =
      BatchallPhase::phaseagreed(sample_challenge, sample_response,
                                 updated_attacker_bid, sample_defender_bid);
  static inline const BatchallState state_after_initial_bid =
      BatchallState{phase_after_initial_bid, empty_ledger};
  static inline const HonorLedger sample_challenge_honor_ledger =
      apply_action_honor(initial_state,
                         ProtocolAction::actchallenge(sample_challenge));
  static inline const HonorLedger sample_break_bid_honor_ledger =
      apply_action_honor(state_after_initial_bid,
                         ProtocolAction::actbreakbid(Side::ATTACKER));
  static inline const bool sample_challenger_may_issue =
      may_issue_batchall(malthus);
  static inline const bool sample_coalition_bid_is_valid =
      valid_coalition_member_bid_b(attacker_coalition,
                                   sample_coalition_member_bid);
  static inline const bool sample_coalition_contains_bear =
      coalition_contains_clan(attacker_coalition, Clan::CLANGHOSTBEAR);
  static inline const bool sample_updated_tonnage_reduced =
      coalition_tonnage(updated_attacker_coalition) <
      coalition_tonnage(attacker_coalition);
  static inline const bool sample_attacker_ready_after_pass = is_ready(
      set_ready(ReadyStatus::NEITHERREADY, Side::ATTACKER), Side::ATTACKER);
  static inline const bool sample_attacker_not_ready_after_clear = !is_ready(
      clear_ready(ReadyStatus::BOTHREADY, Side::ATTACKER), Side::ATTACKER);
  static inline const bool sample_phase_is_bidding =
      phase_after_initial_bid.is_bidding();
  static inline const bool sample_agreed_terminal = phase_agreed.is_terminal();
  static inline const uint64_t sample_phase_depth_before_close =
      phase_after_initial_bid.phase_depth();
  static inline const uint64_t sample_phase_depth_after_close =
      phase_agreed.phase_depth();
  static inline const bool sample_bidding_measure_reduced =
      phase_after_coalition_bid.get_bidding_measure() <
      phase_after_initial_bid.get_bidding_measure();
  static inline const Honor sample_challenge_honor =
      ledger_lookup(sample_challenge_honor_ledger, malthus.cmd_id);
  static inline const Honor sample_break_bid_honor =
      ledger_lookup(sample_break_bid_honor_ledger, malthus.cmd_id);
  static inline const bool sample_challenge_honor_is_one =
      BinInt::eqb(sample_challenge_honor, Z::zpos(Positive::xh()));
  static inline const bool sample_break_bid_honor_is_minus_ten = BinInt::eqb(
      sample_break_bid_honor,
      Z::zneg(Positive::xo(Positive::xi(Positive::xo(Positive::xh())))));
  static inline const uint64_t sample_break_bid_actor_id = []() -> uint64_t {
    auto _cs = phase_after_initial_bid.action_actor_in_phase(
        ProtocolAction::actbreakbid(Side::ATTACKER));
    if (_cs.has_value()) {
      const Commander &cmd = *_cs;
      return cmd.cmd_id;
    } else {
      return 0;
    }
  }();
  static inline const uint64_t sample_attacker_bid_count =
      bid_metrics(sample_attacker_bid).fm_count;
  static inline const uint64_t sample_updated_bid_count =
      bid_metrics(updated_attacker_bid).fm_count;
  static inline const uint64_t sample_state_force_count =
      coalition_state_force(
          std::make_optional<List<CoalitionMember>>(attacker_coalition),
          List<Unit>::nil())
          .length();
};

template <typename A> A ListDef::nth(uint64_t n, const List<A> &l, A default_) {
  if (n == 0) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    }
    const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
    return x;
  } else {
    uint64_t m = n - 1;
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    }
    const auto &[_, l_] = std::get<typename List<A>::Cons>(l.v());
    return nth<A>(m, *l_, std::move(default_));
  }
}
