#include "coalition_bid_honor_trace.h"

Positive Pos::succ(const Positive &x) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    return Positive::xo(succ(*p));
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    return Positive::xi(crane::shared_child(p));
  } else {
    return Positive::xo(Positive::xh());
  }
}

Positive Pos::add(const Positive &x, const Positive &y) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xo(add_carry(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xi(add(*p, *q));
    } else {
      return Positive::xo(succ(*p));
    }
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xi(add(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xo(add(*p, *q));
    } else {
      return Positive::xi(crane::shared_child(p));
    }
  } else {
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xo(succ(*q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xi(crane::shared_child(q));
    } else {
      return Positive::xo(Positive::xh());
    }
  }
}

Positive Pos::add_carry(const Positive &x, const Positive &y) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xi(add_carry(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xo(add_carry(*p, *q));
    } else {
      return Positive::xi(succ(*p));
    }
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xo(add_carry(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xi(add(*p, *q));
    } else {
      return Positive::xo(succ(*p));
    }
  } else {
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Positive::xi(succ(*q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Positive::xo(succ(*q));
    } else {
      return Positive::xi(Positive::xh());
    }
  }
}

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

bool Pos::eqb(const Positive &p, const Positive &q) {
  if (std::holds_alternative<Positive::XI>(p.v())) {
    const auto &[p0] = std::get<Positive::XI>(p.v());
    if (std::holds_alternative<Positive::XI>(q.v())) {
      const auto &[q0] = std::get<Positive::XI>(q.v());
      return eqb(*p0, *q0);
    } else {
      return false;
    }
  } else if (std::holds_alternative<Positive::XO>(p.v())) {
    const auto &[p0] = std::get<Positive::XO>(p.v());
    if (std::holds_alternative<Positive::XO>(q.v())) {
      const auto &[q0] = std::get<Positive::XO>(q.v());
      return eqb(*p0, *q0);
    } else {
      return false;
    }
  } else {
    if (std::holds_alternative<Positive::XH>(q.v())) {
      return true;
    } else {
      return false;
    }
  }
}

Z BinInt::double_(const Z &x) {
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

Z BinInt::succ_double(const Z &x) {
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

Z BinInt::pred_double(const Z &x) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return Z::zneg(Positive::xh());
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[p] = std::get<Z::Zpos>(x.v());
    return Z::zpos(Pos::pred_double(p));
  } else {
    const auto &[p] = std::get<Z::Zneg>(x.v());
    return Z::zneg(Positive::xi(p));
  }
}

Z BinInt::pos_sub(const Positive &x, const Positive &y) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return double_(pos_sub(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return succ_double(pos_sub(*p, *q));
    } else {
      return Z::zpos(Positive::xo(crane::shared_child(p)));
    }
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return pred_double(pos_sub(*p, *q));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return double_(pos_sub(*p, *q));
    } else {
      return Z::zpos(Pos::pred_double(*p));
    }
  } else {
    if (std::holds_alternative<Positive::XI>(y.v())) {
      const auto &[q] = std::get<Positive::XI>(y.v());
      return Z::zneg(Positive::xo(crane::shared_child(q)));
    } else if (std::holds_alternative<Positive::XO>(y.v())) {
      const auto &[q] = std::get<Positive::XO>(y.v());
      return Z::zneg(Pos::pred_double(*q));
    } else {
      return Z::z0();
    }
  }
}

Z BinInt::add(const Z &x, const Z &y) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    return y;
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[x_] = std::get<Z::Zpos>(x.v());
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return x;
    } else if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[y_] = std::get<Z::Zpos>(y.v());
      return Z::zpos(Pos::add(x_, y_));
    } else {
      const auto &[y_] = std::get<Z::Zneg>(y.v());
      return pos_sub(x_, y_);
    }
  } else {
    const auto &[x_] = std::get<Z::Zneg>(x.v());
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return x;
    } else if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[y_] = std::get<Z::Zpos>(y.v());
      return pos_sub(y_, x_);
    } else {
      const auto &[y_] = std::get<Z::Zneg>(y.v());
      return Z::zneg(Pos::add(x_, y_));
    }
  }
}

bool BinInt::eqb(const Z &x, const Z &y) {
  if (std::holds_alternative<Z::Z0>(x.v())) {
    if (std::holds_alternative<Z::Z0>(y.v())) {
      return true;
    } else {
      return false;
    }
  } else if (std::holds_alternative<Z::Zpos>(x.v())) {
    const auto &[p] = std::get<Z::Zpos>(x.v());
    if (std::holds_alternative<Z::Zpos>(y.v())) {
      const auto &[q] = std::get<Z::Zpos>(y.v());
      return Pos::eqb(p, q);
    } else {
      return false;
    }
  } else {
    const auto &[p] = std::get<Z::Zneg>(x.v());
    if (std::holds_alternative<Z::Zneg>(y.v())) {
      const auto &[q] = std::get<Z::Zneg>(y.v());
      return Pos::eqb(p, q);
    } else {
      return false;
    }
  }
}

bool
CoalitionBidHonorTraceCase::clan_eq_dec(CoalitionBidHonorTraceCase::Clan c1,
                                        CoalitionBidHonorTraceCase::Clan c2) {
  switch (c1) {
  case Clan::CLANWOLF: {
    switch (c2) {
    case Clan::CLANWOLF: {
      return true;
    }
    default: {
      return false;
    }
    }
    break;
  }
  case Clan::CLANJADEFALCON: {
    switch (c2) {
    case Clan::CLANJADEFALCON: {
      return true;
    }
    default: {
      return false;
    }
    }
    break;
  }
  case Clan::CLANGHOSTBEAR: {
    switch (c2) {
    case Clan::CLANGHOSTBEAR: {
      return true;
    }
    default: {
      return false;
    }
    }
    break;
  }
  default:
    std::unreachable();
  }
}

bool CoalitionBidHonorTraceCase::clan_eqb(CoalitionBidHonorTraceCase::Clan c1,
                                          CoalitionBidHonorTraceCase::Clan c2) {
  if (clan_eq_dec(c1, c2)) {
    return true;
  }
  return false;
}

uint64_t
CoalitionBidHonorTraceCase::rank_to_nat(CoalitionBidHonorTraceCase::Rank r) {
  switch (r) {
  case Rank::WARRIOR: {
    return 0;
  }
  case Rank::STARCAPTAIN: {
    return 3;
  }
  case Rank::STARCOLONEL: {
    return 4;
  }
  default:
    std::unreachable();
  }
}

bool CoalitionBidHonorTraceCase::rank_le(CoalitionBidHonorTraceCase::Rank r1,
                                         CoalitionBidHonorTraceCase::Rank r2) {
  return rank_to_nat(r1) <= rank_to_nat(r2);
}

bool CoalitionBidHonorTraceCase::may_issue_batchall(
    const CoalitionBidHonorTraceCase::Commander &c) {
  return rank_le(Rank::STARCAPTAIN, c.cmd_rank);
}

uint64_t CoalitionBidHonorTraceCase::weight_class_value(
    CoalitionBidHonorTraceCase::WeightClass w) {
  switch (w) {
  case WeightClass::LIGHT: {
    return 10;
  }
  case WeightClass::HEAVY: {
    return 15;
  }
  case WeightClass::ASSAULT: {
    return 18;
  }
  default:
    std::unreachable();
  }
}

uint64_t CoalitionBidHonorTraceCase::unit_class_bonus(
    CoalitionBidHonorTraceCase::UnitClass c) {
  switch (c) {
  case UnitClass::OMNIMECH: {
    return 20;
  }
  case UnitClass::BATTLEMECH: {
    return 10;
  }
  case UnitClass::ELEMENTAL: {
    return 15;
  }
  default:
    std::unreachable();
  }
}

uint64_t CoalitionBidHonorTraceCase::unit_skill(
    const CoalitionBidHonorTraceCase::Unit &u) {
  return u.unit_gunnery + u.unit_piloting;
}

uint64_t CoalitionBidHonorTraceCase::skill_bv_multiplier_num(uint64_t skill) {
  if (skill <= 4) {
    return 6;
  }
  if (skill <= 6) {
    return 5;
  }
  if (skill <= 8) {
    return 4;
  }
  return 3;
}

uint64_t CoalitionBidHonorTraceCase::unit_base_bv(
    const CoalitionBidHonorTraceCase::Unit &u) {
  return u.unit_tonnage * weight_class_value(u.unit_weight);
}

uint64_t CoalitionBidHonorTraceCase::unit_tech_bv(
    const CoalitionBidHonorTraceCase::Unit &u) {
  uint64_t base = unit_base_bv(u);
  if (u.unit_is_clan) {
    return base + base / 2;
  }
  return base;
}

uint64_t CoalitionBidHonorTraceCase::unit_battle_value(
    const CoalitionBidHonorTraceCase::Unit &u) {
  uint64_t tech_bv = unit_tech_bv(u);
  return tech_bv * skill_bv_multiplier_num(unit_skill(u)) / 4;
}

uint64_t CoalitionBidHonorTraceCase::unit_effective_combat_rating(
    const CoalitionBidHonorTraceCase::Unit &u) {
  return unit_battle_value(u) + unit_class_bonus(u.unit_class);
}

CoalitionBidHonorTraceCase::ForceMetrics
CoalitionBidHonorTraceCase::unit_to_metrics(
    const CoalitionBidHonorTraceCase::Unit &u) {
  return ForceMetrics{UINT64_C(1), u.unit_tonnage,
                      u.unit_is_elite ? UINT64_C(1) : UINT64_C(0),
                      u.unit_is_clan ? UINT64_C(1) : UINT64_C(0),
                      unit_battle_value(u), unit_effective_combat_rating(u)};
}

CoalitionBidHonorTraceCase::ForceMetrics
CoalitionBidHonorTraceCase::metrics_add(
    const CoalitionBidHonorTraceCase::ForceMetrics &m1,
    const CoalitionBidHonorTraceCase::ForceMetrics &m2) {
  return ForceMetrics{m1.fm_count + m2.fm_count, m1.fm_tonnage + m2.fm_tonnage,
                      m1.fm_elite_count + m2.fm_elite_count,
                      m1.fm_clan_count + m2.fm_clan_count,
                      m1.fm_total_bv + m2.fm_total_bv,
                      m1.fm_total_ecr + m2.fm_total_ecr};
}

CoalitionBidHonorTraceCase::ForceMetrics
CoalitionBidHonorTraceCase::force_metrics(
    const List<CoalitionBidHonorTraceCase::Unit> &f) {
  return f.template fold_right<CoalitionBidHonorTraceCase::ForceMetrics>(
      [](const CoalitionBidHonorTraceCase::Unit &u,
         const CoalitionBidHonorTraceCase::ForceMetrics &acc) {
        return metrics_add(unit_to_metrics(u), acc);
      },
      empty_metrics);
}

bool CoalitionBidHonorTraceCase::metrics_total_lt(
    const CoalitionBidHonorTraceCase::ForceMetrics &m1,
    const CoalitionBidHonorTraceCase::ForceMetrics &m2) {
  return m1.fm_total_ecr < m2.fm_total_ecr;
}

CoalitionBidHonorTraceCase::Force CoalitionBidHonorTraceCase::coalition_force(
    const List<CoalitionBidHonorTraceCase::CoalitionMember> &c) {
  return c.template flat_map<CoalitionBidHonorTraceCase::Unit>(
      [](const CoalitionBidHonorTraceCase::CoalitionMember &c0) {
        return c0.cm_force;
      });
}

CoalitionBidHonorTraceCase::ForceMetrics
CoalitionBidHonorTraceCase::coalition_metrics(
    const List<CoalitionBidHonorTraceCase::CoalitionMember> &c) {
  return force_metrics(coalition_force(c));
}

bool CoalitionBidHonorTraceCase::coalition_contains_clan(
    const List<CoalitionBidHonorTraceCase::CoalitionMember> &c,
    CoalitionBidHonorTraceCase::Clan clan) {
  return c.existsb([=](const CoalitionBidHonorTraceCase::CoalitionMember &m) {
    return clan_eqb(m.cm_clan, clan);
  });
}

uint64_t CoalitionBidHonorTraceCase::coalition_tonnage(
    const List<CoalitionBidHonorTraceCase::CoalitionMember> &c) {
  return coalition_metrics(c).fm_tonnage;
}

CoalitionBidHonorTraceCase::Coalition
CoalitionBidHonorTraceCase::update_coalition_force(
    const List<CoalitionBidHonorTraceCase::CoalitionMember> &c, uint64_t idx,
    const List<CoalitionBidHonorTraceCase::Unit> &new_force) {
  if (std::holds_alternative<
          List<CoalitionBidHonorTraceCase::CoalitionMember>::Nil>(c.v())) {
    return List<CoalitionBidHonorTraceCase::CoalitionMember>::nil();
  } else {
    const auto &[m, rest] = std::get<
        List<CoalitionBidHonorTraceCase::CoalitionMember>::Cons>(c.v());
    if (idx == 0) {
      return List<CoalitionBidHonorTraceCase::CoalitionMember>::cons(
          CoalitionMember{m.cm_clan, m.cm_commander, new_force},
          crane::shared_child(rest));
    }
    uint64_t n = idx - 1;
    return List<CoalitionBidHonorTraceCase::CoalitionMember>::cons(
        m, update_coalition_force(*rest, n, new_force));
  }
}

CoalitionBidHonorTraceCase::ForceMetrics
CoalitionBidHonorTraceCase::bid_metrics(
    const CoalitionBidHonorTraceCase::ForceBid &b) {
  return force_metrics(b.bid_force);
}

std::optional<CoalitionBidHonorTraceCase::Commander>
CoalitionBidHonorTraceCase::coalition_lead_commander(
    const List<CoalitionBidHonorTraceCase::CoalitionMember> &c) {
  if (std::holds_alternative<
          List<CoalitionBidHonorTraceCase::CoalitionMember>::Nil>(c.v())) {
    return std::optional<CoalitionBidHonorTraceCase::Commander>();
  } else {
    const auto &[m, _] = std::get<
        List<CoalitionBidHonorTraceCase::CoalitionMember>::Cons>(c.v());
    return std::make_optional<CoalitionBidHonorTraceCase::Commander>(
        m.cm_commander);
  }
}

std::optional<CoalitionBidHonorTraceCase::ForceBid>
CoalitionBidHonorTraceCase::coalition_to_bid(
    const List<CoalitionBidHonorTraceCase::CoalitionMember> &c,
    CoalitionBidHonorTraceCase::Side side) {
  auto _cs = coalition_lead_commander(c);
  if (_cs.has_value()) {
    const CoalitionBidHonorTraceCase::Commander &cmd = *_cs;
    return std::make_optional<CoalitionBidHonorTraceCase::ForceBid>(
        ForceBid{coalition_force(c), side, cmd});
  }
  return std::optional<CoalitionBidHonorTraceCase::ForceBid>();
}

CoalitionBidHonorTraceCase::Coalition
CoalitionBidHonorTraceCase::apply_coalition_member_bid(
    const List<CoalitionBidHonorTraceCase::CoalitionMember> &c,
    const CoalitionBidHonorTraceCase::CoalitionMemberBid &cbid) {
  return update_coalition_force(c, cbid.cmb_member_index, cbid.cmb_new_force);
}

bool CoalitionBidHonorTraceCase::valid_coalition_member_bid_b(
    const List<CoalitionBidHonorTraceCase::CoalitionMember> &c,
    const CoalitionBidHonorTraceCase::CoalitionMemberBid &cbid) {
  return cbid.cmb_member_index < c.length() &&
         metrics_total_lt(
             force_metrics(cbid.cmb_new_force),
             force_metrics(ListDef::nth<CoalitionBidHonorTraceCase::Force>(
                 cbid.cmb_member_index,
                 c.template map<CoalitionBidHonorTraceCase::Force>(
                     [](const CoalitionBidHonorTraceCase::CoalitionMember &c0) {
                       return c0.cm_force;
                     }),
                 List<CoalitionBidHonorTraceCase::Unit>::nil())));
}

bool
CoalitionBidHonorTraceCase::is_ready(CoalitionBidHonorTraceCase::ReadyStatus rs,
                                     CoalitionBidHonorTraceCase::Side side) {
  switch (rs) {
  case ReadyStatus::NEITHERREADY: {
    return false;
  }
  case ReadyStatus::ATTACKERREADY: {
    switch (side) {
    case Side::ATTACKER: {
      return true;
    }
    case Side::DEFENDER: {
      return false;
    }
    default:
      std::unreachable();
    }
    break;
  }
  case ReadyStatus::DEFENDERREADY: {
    switch (side) {
    case Side::ATTACKER: {
      return false;
    }
    case Side::DEFENDER: {
      return true;
    }
    default:
      std::unreachable();
    }
    break;
  }
  case ReadyStatus::BOTHREADY: {
    return true;
  }
  default:
    std::unreachable();
  }
}

CoalitionBidHonorTraceCase::ReadyStatus CoalitionBidHonorTraceCase::set_ready(
    CoalitionBidHonorTraceCase::ReadyStatus rs,
    CoalitionBidHonorTraceCase::Side side) {
  switch (rs) {
  case ReadyStatus::NEITHERREADY: {
    switch (side) {
    case Side::ATTACKER: {
      return ReadyStatus::ATTACKERREADY;
    }
    case Side::DEFENDER: {
      return ReadyStatus::DEFENDERREADY;
    }
    default:
      std::unreachable();
    }
    break;
  }
  case ReadyStatus::ATTACKERREADY: {
    switch (side) {
    case Side::ATTACKER: {
      return rs;
    }
    case Side::DEFENDER: {
      return ReadyStatus::BOTHREADY;
    }
    default:
      std::unreachable();
    }
    break;
  }
  case ReadyStatus::DEFENDERREADY: {
    switch (side) {
    case Side::ATTACKER: {
      return ReadyStatus::BOTHREADY;
    }
    case Side::DEFENDER: {
      return rs;
    }
    default:
      std::unreachable();
    }
    break;
  }
  case ReadyStatus::BOTHREADY: {
    return rs;
  }
  default:
    std::unreachable();
  }
}

CoalitionBidHonorTraceCase::ReadyStatus CoalitionBidHonorTraceCase::clear_ready(
    CoalitionBidHonorTraceCase::ReadyStatus rs,
    CoalitionBidHonorTraceCase::Side side) {
  switch (rs) {
  case ReadyStatus::NEITHERREADY: {
    return rs;
  }
  case ReadyStatus::ATTACKERREADY: {
    switch (side) {
    case Side::ATTACKER: {
      return ReadyStatus::NEITHERREADY;
    }
    case Side::DEFENDER: {
      return rs;
    }
    default:
      std::unreachable();
    }
    break;
  }
  case ReadyStatus::DEFENDERREADY: {
    switch (side) {
    case Side::ATTACKER: {
      return rs;
    }
    case Side::DEFENDER: {
      return ReadyStatus::NEITHERREADY;
    }
    default:
      std::unreachable();
    }
    break;
  }
  case ReadyStatus::BOTHREADY: {
    switch (side) {
    case Side::ATTACKER: {
      return ReadyStatus::DEFENDERREADY;
    }
    case Side::DEFENDER: {
      return ReadyStatus::ATTACKERREADY;
    }
    default:
      std::unreachable();
    }
    break;
  }
  default:
    std::unreachable();
  }
}

CoalitionBidHonorTraceCase::Force
CoalitionBidHonorTraceCase::coalition_state_force(
    const std::optional<List<CoalitionBidHonorTraceCase::CoalitionMember>> &cs,
    List<CoalitionBidHonorTraceCase::Unit> fallback) {
  if (cs.has_value()) {
    const List<CoalitionBidHonorTraceCase::CoalitionMember> &c = *cs;
    return coalition_force(c);
  }
  return fallback;
}

CoalitionBidHonorTraceCase::Honor CoalitionBidHonorTraceCase::ledger_lookup(
    const List<std::pair<uint64_t, Z>> &ledger, uint64_t warrior_id) {
  if (std::holds_alternative<List<std::pair<uint64_t, Z>>::Nil>(ledger.v())) {
    return Z::z0();
  } else {
    const auto &[h, rest] =
        std::get<List<std::pair<uint64_t, Z>>::Cons>(ledger.v());
    const auto &[id, honor] = h;
    if (id == warrior_id) {
      return honor;
    }
    return ledger_lookup(*rest, warrior_id);
  }
}

CoalitionBidHonorTraceCase::HonorLedger
CoalitionBidHonorTraceCase::ledger_update_by_id(
    const List<std::pair<uint64_t, Z>> &ledger, uint64_t warrior_id,
    const Z &new_honor) {
  if (std::holds_alternative<List<std::pair<uint64_t, Z>>::Nil>(ledger.v())) {
    return List<std::pair<uint64_t, Z>>::cons(
        std::make_pair(warrior_id, new_honor),
        List<std::pair<uint64_t, Z>>::nil());
  } else {
    const auto &[h, rest] =
        std::get<List<std::pair<uint64_t, Z>>::Cons>(ledger.v());
    const auto &[id, honor] = h;
    return id == warrior_id
        ? List<std::pair<uint64_t, Z>>::cons(std::make_pair(id, new_honor),
                                             crane::shared_child(rest))
        : List<std::pair<uint64_t, Z>>::cons(
              std::make_pair(id, honor),
              ledger_update_by_id(*rest, warrior_id, new_honor));
  }
}

CoalitionBidHonorTraceCase::HonorLedger
CoalitionBidHonorTraceCase::update_honor(
    const List<std::pair<uint64_t, Z>> &ledger,
    const CoalitionBidHonorTraceCase::Commander &actor, const Z &delta) {
  return ledger_update_by_id(
      ledger, actor.cmd_id,
      BinInt::add(ledger_lookup(ledger, actor.cmd_id), delta));
}

CoalitionBidHonorTraceCase::Honor
CoalitionBidHonorTraceCase::refusal_honor_delta(
    const CoalitionBidHonorTraceCase::RefusalReason &r) {
  if (std::holds_alternative<
          CoalitionBidHonorTraceCase::RefusalReason::RefusalInsufficientRank>(
          r.v())) {
    return Z::z0();
  } else {
    return Z::zneg(Positive::xh());
  }
}

CoalitionBidHonorTraceCase::Honor
CoalitionBidHonorTraceCase::protocol_honor_delta(
    const CoalitionBidHonorTraceCase::ProtocolAction &action) {
  if (std::holds_alternative<
          CoalitionBidHonorTraceCase::ProtocolAction::ActChallenge>(action.v())) {
    return Z::zpos(Positive::xh());
  } else if (
      std::holds_alternative<
          CoalitionBidHonorTraceCase::ProtocolAction::ActRespond>(action.v())) {
    return Z::zpos(Positive::xh());
  } else if (
      std::holds_alternative<
          CoalitionBidHonorTraceCase::ProtocolAction::ActRefuse>(action.v())) {
    const auto &[reason] =
        std::get<CoalitionBidHonorTraceCase::ProtocolAction::ActRefuse>(
            action.v());
    return refusal_honor_delta(reason);
  } else if (
      std::holds_alternative<
          CoalitionBidHonorTraceCase::ProtocolAction::ActClose>(action.v())) {
    return Z::zpos(Positive::xh());
  } else if (
      std::holds_alternative<
          CoalitionBidHonorTraceCase::ProtocolAction::ActWithdraw>(action.v())) {
    return Z::zneg(Positive::xo(Positive::xh()));
  } else if (
      std::holds_alternative<
          CoalitionBidHonorTraceCase::ProtocolAction::ActBreakBid>(action.v())) {
    return Z::zneg(Positive::xo(Positive::xi(Positive::xo(Positive::xh()))));
  } else {
    return Z::z0();
  }
}

CoalitionBidHonorTraceCase::HonorLedger
CoalitionBidHonorTraceCase::apply_action_honor(
    const CoalitionBidHonorTraceCase::BatchallState &state,
    const CoalitionBidHonorTraceCase::ProtocolAction &action) {
  auto _cs = state.bs_phase.action_actor_in_phase(action);
  if (_cs.has_value()) {
    const CoalitionBidHonorTraceCase::Commander &actor = *_cs;
    return update_honor(state.bs_honor, actor, protocol_honor_delta(action));
  }
  return state.bs_honor;
}
