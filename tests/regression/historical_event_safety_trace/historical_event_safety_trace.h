#pragma once
/// @file

#include "crane_fn.h"
#include "saturating.h"
#include <algorithm>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <numeric>
#include <ranges>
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
};

struct HistoricalEventSafetyTraceCase {
  struct State {
    uint64_t reservoir_level_cm;
    uint64_t downstream_stage_cm;
    uint64_t gate_open_pct;
  };

  struct PlantConfig {
    uint64_t max_reservoir_cm;
    uint64_t max_downstream_cm;
    uint64_t gate_capacity_cm;
    uint64_t forecast_error_pct;
    uint64_t gate_slew_pct;
    uint64_t max_stage_rise_cm;
    uint64_t reservoir_area_min_cm2;
    uint64_t reservoir_area_max_cm2;
    crane::fn<uint64_t(uint64_t)> reservoir_area_curve_cm2;
    uint64_t design_head_cm;
    uint64_t timestep_s;
  };

  static bool is_safe_bool(const PlantConfig &pconf, const State &s);

  struct InflowRecord {
    uint64_t ir_timestep;
    uint64_t ir_inflow_cm;
  };

  using HistoricalEvent = List<InflowRecord>;
  static uint64_t event_to_inflow(const List<InflowRecord> &event,
                                  uint64_t default_inflow, uint64_t t);

  struct TestResult {
    uint64_t tr_event_name;
    bool tr_initial_safe;
    bool tr_final_safe;
    uint64_t tr_max_level;
    uint64_t tr_max_stage;
  };

  template <typename F, typename G, typename H>
    requires std::is_invocable_r_v<uint64_t, F &, uint64_t &> &&
             std::is_invocable_r_v<uint64_t, G &, const State &, uint64_t &> &&
             std::is_invocable_r_v<uint64_t, H &, uint64_t &>
  static State step_hist(F &&inflow, G &&ctrl, H &&stage_fn,
                         const PlantConfig &pconf, const State &s, uint64_t t) {
    uint64_t out = std::min(pconf.gate_capacity_cm * ctrl(s, t) / 100,
                            s.reservoir_level_cm + inflow(t));
    uint64_t new_level =
        crane::saturating_sub(s.reservoir_level_cm + inflow(t), out);
    uint64_t new_stage = stage_fn(out);
    return State{new_level, new_stage, ctrl(s, t)};
  }

  template <typename F, typename G, typename H>
  static std::pair<std::pair<State, uint64_t>, uint64_t>
  simulate_with_max(F &&inflow, G &&ctrl, H &&stage_fn,
                    const PlantConfig &pconf, uint64_t horizon, const State &s,
                    uint64_t max_level, uint64_t max_stage) {
    if (horizon == 0) {
      return std::make_pair(std::make_pair(s, max_level), max_stage);
    }
    uint64_t k = horizon - 1;
    State s_ = step_hist(inflow, ctrl, stage_fn, pconf, s, k);
    return simulate_with_max(inflow, ctrl, stage_fn, pconf, k, s_,
                             std::max(max_level, s_.reservoir_level_cm),
                             std::max(max_stage, s_.downstream_stage_cm));
  }

  template <typename F, typename G>
  static TestResult
  run_historical_test(const PlantConfig &pconf, List<InflowRecord> event,
                      uint64_t default_inflow, F &&ctrl, G &&stage_fn,
                      const State &initial_state, uint64_t horizon,
                      uint64_t event_id) {
    crane::fn<uint64_t(uint64_t)> inflow =
        [=, event = std::move(event)](uint64_t _x0) -> uint64_t {
          return event_to_inflow(event, default_inflow, _x0);
        };
    bool initial_safe = is_safe_bool(pconf, initial_state);
    auto [p, max_stg] = simulate_with_max(std::move(inflow), ctrl, stage_fn,
                                          pconf, horizon, initial_state, 0, 0);
    auto [final_state, max_lev] = std::move(p);
    bool final_safe = is_safe_bool(pconf, final_state);
    return TestResult{event_id, initial_safe, final_safe, max_lev, max_stg};
  }

  static bool test_passes(const TestResult &result);
  static bool all_tests_pass(const List<TestResult> &results);
  using RatingTable = List<std::pair<uint64_t, uint64_t>>;
  static uint64_t
  stage_from_table(const List<std::pair<uint64_t, uint64_t>> &tbl,
                   uint64_t base_stage, uint64_t out);

  struct MonotoneRatingTable {
    RatingTable mrt_table;
  };

  [[gnu::used]] static inline const HistoricalEvent flood_1983_inflows =
      List<InflowRecord>::of(
          {InflowRecord{0, 50}, InflowRecord{1, 75}, InflowRecord{2, 100},
           InflowRecord{3, 150}, InflowRecord{4, 200}, InflowRecord{5, 250},
           InflowRecord{6, 300}, InflowRecord{7, 250}, InflowRecord{8, 200},
           InflowRecord{9, 150}});
  [[gnu::used]] static inline const HistoricalEvent flood_2011_inflows =
      List<InflowRecord>::of(
          {InflowRecord{0, 100}, InflowRecord{1, 150}, InflowRecord{2, 200},
           InflowRecord{3, 300}, InflowRecord{4, 400}, InflowRecord{5, 350},
           InflowRecord{6, 300}, InflowRecord{7, 250}, InflowRecord{8, 200},
           InflowRecord{9, 150}});
  static inline const HistoricalEvent dual_peak_scenario =
      List<InflowRecord>::of(
          {InflowRecord{0, 30}, InflowRecord{1, 60}, InflowRecord{2, 120},
           InflowRecord{3, 200}, InflowRecord{4, 300}, InflowRecord{5, 380},
           InflowRecord{6, 420}, InflowRecord{7, 400}, InflowRecord{8, 350},
           InflowRecord{9, 280}});
  [[gnu::used]] static inline const PlantConfig hist_witness_plant =
      PlantConfig{
          500,
          500,
          500,
          1,
          5,
          10,
          100,
          100,
          [](uint64_t) { return UINT64_C(100); },
          100,
          1};
  static uint64_t hist_witness_stage(uint64_t out);
  static uint64_t hist_witness_ctrl(const State &s, uint64_t _x);
  [[gnu::used]] static inline const State hist_witness_initial =
      State{50, 0, 0};
  static inline const TestResult hist_test_1983 = run_historical_test(
      hist_witness_plant, flood_1983_inflows, 0, hist_witness_ctrl,
      hist_witness_stage, hist_witness_initial, 10, 1983);
  static inline const TestResult hist_test_2011 = run_historical_test(
      hist_witness_plant, flood_2011_inflows, 0, hist_witness_ctrl,
      hist_witness_stage, hist_witness_initial, 10, 2011);
  static inline const PlantConfig hoover_dam_config = PlantConfig{
      2200,
      100,
      500,
      15,
      5,
      10,
      1000,
      1000,
      [](uint64_t) { return UINT64_C(1000); },
      200,
      60};
  static inline const State hoover_initial_state = State{1500, 20, 0};
  static uint64_t hoover_controller(const State &s, uint64_t _x);
  [[gnu::used]] static inline const MonotoneRatingTable hoover_rating_table =
      MonotoneRatingTable{List<std::pair<uint64_t, uint64_t>>::of(
          {std::make_pair(UINT64_C(100), UINT64_C(30)),
           std::make_pair(UINT64_C(200), UINT64_C(45)),
           std::make_pair(UINT64_C(300), UINT64_C(60)),
           std::make_pair(UINT64_C(400), UINT64_C(75)),
           std::make_pair(UINT64_C(500), UINT64_C(90))})};
  static uint64_t hoover_stage_from_rating(uint64_t out);
  static inline const TestResult hoover_test = run_historical_test(
      hoover_dam_config, dual_peak_scenario, 0, hoover_controller,
      hoover_stage_from_rating, hoover_initial_state, 10, 9001);

  struct HistoricalScenarioBundle {
    PlantConfig hsb_hist_plant;
    MonotoneRatingTable hsb_hist_table;
    State hsb_hist_initial;
    TestResult hsb_test_1983;
    TestResult hsb_test_2011;
    PlantConfig hsb_hoover_plant;
    TestResult hsb_hoover_test;
  };

  static inline const HistoricalScenarioBundle historical_bundle =
      HistoricalScenarioBundle{hist_witness_plant, hoover_rating_table,
                               hist_witness_initial, hist_test_1983,
                               hist_test_2011, hoover_dam_config, hoover_test};
  static uint64_t historical_lookup_1983(uint64_t t);
  static uint64_t historical_lookup_2011(uint64_t t);
  static bool witness_test_initial_safe_at(uint64_t h);
  static uint64_t witness_test_peak_level_at(uint64_t h);
  static uint64_t hoover_controller_sample(uint64_t level);
  static uint64_t hoover_stage_sample(uint64_t out);
  static inline const uint64_t sample_bundle_test_count = []() {
    List<TestResult> l_ = List<TestResult>::cons(
        historical_bundle.hsb_test_2011,
        List<TestResult>::cons(historical_bundle.hsb_hoover_test,
                               List<TestResult>::nil()));
    return l_.length() + 1;
  }();
  static inline const bool sample_bundle_initial_safe =
      historical_bundle.hsb_test_1983.tr_initial_safe;
  static inline const uint64_t sample_bundle_hist_2011_id =
      historical_bundle.hsb_test_2011.tr_event_name;
  static inline const bool sample_all_tests_pass =
      all_tests_pass(List<TestResult>::of(
          {historical_bundle.hsb_test_1983, historical_bundle.hsb_test_2011,
           historical_bundle.hsb_hoover_test}));
};
