#pragma once
/// @file

#include "crane_fn.h"
#include "saturating.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <numeric>
#include <optional>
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

  /// find whether a boolean function is satisfied by all the elements of a
  /// list.
  template <typename F>
    requires std::is_invocable_r_v<bool, F &, A &>
  bool forallb(F &&f) const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_forallb {
      A a;
    };

    using _frame = std::variant<_call, _after_forallb>;
    bool _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = true;
        } else {
          const auto &[a, l0] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_forallb{a});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [a] = std::move(std::get<_after_forallb>(_popped));
        _stack.pop_back();
        _result = f(a) && _result;
      }
    }
    return _result;
  }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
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
};

struct ValidatedPumpDeliveryTraceCase {
  struct Mg_dL {
    uint64_t mg_dL_val;
  };

  struct Grams {
    uint64_t grams_val;
  };

  using Carbs_g = Grams;
  using Minutes = uint64_t;
  using DIA_minutes = uint64_t;
  using Insulin_twentieth = uint64_t;
  static constexpr uint64_t ONE_UNIT = 20;
  static constexpr uint64_t BG_LEVEL2_HYPO = 54;
  static constexpr uint64_t BG_HYPO = 70;
  static constexpr uint64_t BG_HYPER = 180;
  static constexpr uint64_t BG_METER_MIN = 20;
  static constexpr uint64_t BG_METER_MAX = 600;
  static constexpr uint64_t CARBS_SANITY_MAX = 200;
  static bool bg_in_meter_range(const Mg_dL &bg);
  static bool carbs_reasonable(const Grams &carbs);

  struct Config {
    uint64_t cfg_bg_rise_per_gram;
    uint64_t cfg_conservative_cob_absorption_percent;
    uint64_t cfg_suspend_threshold_mg_dl;
    uint64_t cfg_stacking_warning_threshold_min;
    uint64_t cfg_iob_high_threshold_twentieths;
  };

  [[gnu::used]] static inline const Config default_config =
      Config{4, 30, 80, 60, 200};
  enum class ActivityState {
    ACTIVITY_NORMAL,
    ACTIVITY_LIGHTEXERCISE,
    ACTIVITY_MODERATEEXERCISE,
    ACTIVITY_INTENSEEXERCISE,
    ACTIVITY_ILLNESS,
    ACTIVITY_STRESS
  };

  template <typename P>
  static P ActivityState_rect(P activity_Normal, P activity_LightExercise,
                              P activity_ModerateExercise,
                              P activity_IntenseExercise, P activity_Illness,
                              P activity_Stress, ActivityState a) {
    switch (a) {
    case ActivityState::ACTIVITY_NORMAL: {
      return activity_Normal;
    }
    case ActivityState::ACTIVITY_LIGHTEXERCISE: {
      return activity_LightExercise;
    }
    case ActivityState::ACTIVITY_MODERATEEXERCISE: {
      return activity_ModerateExercise;
    }
    case ActivityState::ACTIVITY_INTENSEEXERCISE: {
      return activity_IntenseExercise;
    }
    case ActivityState::ACTIVITY_ILLNESS: {
      return activity_Illness;
    }
    case ActivityState::ACTIVITY_STRESS: {
      return activity_Stress;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P ActivityState_rec(P activity_Normal, P activity_LightExercise,
                             P activity_ModerateExercise,
                             P activity_IntenseExercise, P activity_Illness,
                             P activity_Stress, ActivityState a) {
    return ActivityState_rect<P>(
        std::move(activity_Normal), std::move(activity_LightExercise),
        std::move(activity_ModerateExercise),
        std::move(activity_IntenseExercise), std::move(activity_Illness),
        std::move(activity_Stress), a);
  }

  static uint64_t isf_activity_modifier(ActivityState state);
  static uint64_t icr_activity_modifier(ActivityState state);

  struct FaultStatus {
    // TYPES
    struct Fault_None {};

    struct Fault_Occlusion {};

    struct Fault_LowReservoir {
      uint64_t a0;
    };

    struct Fault_BatteryLow {};

    struct Fault_Unknown {};

    using variant_t =
        std::variant<Fault_None, Fault_Occlusion, Fault_LowReservoir,
                     Fault_BatteryLow, Fault_Unknown>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    FaultStatus() {}

    explicit FaultStatus(Fault_None _v) : v_(_v) {}

    explicit FaultStatus(Fault_Occlusion _v) : v_(_v) {}

    explicit FaultStatus(Fault_LowReservoir _v) : v_(std::move(_v)) {}

    explicit FaultStatus(Fault_BatteryLow _v) : v_(_v) {}

    explicit FaultStatus(Fault_Unknown _v) : v_(_v) {}

    static FaultStatus fault_none() { return FaultStatus(Fault_None{}); }

    static FaultStatus fault_occlusion() {
      return FaultStatus(Fault_Occlusion{});
    }

    static FaultStatus fault_lowreservoir(uint64_t a0) {
      return FaultStatus(Fault_LowReservoir{a0});
    }

    static FaultStatus fault_batterylow() {
      return FaultStatus(Fault_BatteryLow{});
    }

    static FaultStatus fault_unknown() { return FaultStatus(Fault_Unknown{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    bool fault_blocks_bolus() const {
      if (std::holds_alternative<Fault_None>(this->v())) {
        return false;
      } else if (std::holds_alternative<Fault_LowReservoir>(this->v())) {
        const auto &[remaining] = std::get<Fault_LowReservoir>(this->v());
        return remaining < 10;
      } else if (std::holds_alternative<Fault_BatteryLow>(this->v())) {
        return false;
      } else {
        return true;
      }
    }

    template <typename P, typename F>
    P FaultStatus_rec(P fault_None, P fault_Occlusion, F &&fault_LowReservoir,
                      P fault_BatteryLow, P fault_Unknown) const {
      return this->template FaultStatus_rect<P>(
          std::move(fault_None), std::move(fault_Occlusion), fault_LowReservoir,
          std::move(fault_BatteryLow), std::move(fault_Unknown));
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P FaultStatus_rect(P fault_None, P fault_Occlusion, F &&fault_LowReservoir,
                       P fault_BatteryLow, P fault_Unknown) const {
      if (std::holds_alternative<Fault_None>(this->v())) {
        return fault_None;
      } else if (std::holds_alternative<Fault_Occlusion>(this->v())) {
        return fault_Occlusion;
      } else if (std::holds_alternative<Fault_LowReservoir>(this->v())) {
        const auto &[n] = std::get<Fault_LowReservoir>(this->v());
        return fault_LowReservoir(n);
      } else if (std::holds_alternative<Fault_BatteryLow>(this->v())) {
        return fault_BatteryLow;
      } else {
        return fault_Unknown;
      }
    }
  };

  enum class InsulinType { INSULIN_HUMALOG, INSULIN_ASPART, INSULIN_LISPRO };

  template <typename P>
  static P InsulinType_rect(P insulin_Humalog, P insulin_Aspart,
                            P insulin_Lispro, InsulinType i) {
    switch (i) {
    case InsulinType::INSULIN_HUMALOG: {
      return insulin_Humalog;
    }
    case InsulinType::INSULIN_ASPART: {
      return insulin_Aspart;
    }
    case InsulinType::INSULIN_LISPRO: {
      return insulin_Lispro;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P InsulinType_rec(P insulin_Humalog, P insulin_Aspart,
                           P insulin_Lispro, InsulinType i) {
    return InsulinType_rect<P>(std::move(insulin_Humalog),
                               std::move(insulin_Aspart),
                               std::move(insulin_Lispro), i);
  }

  static Minutes peak_time(InsulinType itype, uint64_t _x);

  struct BolusEvent {
    uint64_t be_dose_twentieths;
    Minutes be_time_minutes;
  };

  static uint64_t div_ceil(uint64_t a, uint64_t b);
  static bool event_time_valid(uint64_t now, const BolusEvent &event);
  static bool history_times_valid(uint64_t now, const List<BolusEvent> &events);
  static bool history_sorted_from(uint64_t prev,
                                  const List<BolusEvent> &events);
  static bool history_sorted_desc(const List<BolusEvent> &events);
  static bool history_valid(uint64_t now, const List<BolusEvent> &events);
  static uint64_t bilinear_iob_fraction(uint64_t elapsed, uint64_t dia,
                                        InsulinType itype);
  static Insulin_twentieth
  bilinear_iob_from_bolus(uint64_t now, const BolusEvent &event, uint64_t dia,
                          InsulinType itype);
  static Insulin_twentieth total_bilinear_iob(uint64_t now,
                                              const List<BolusEvent> &events,
                                              uint64_t dia, InsulinType itype);
  static Mg_dL apply_sensor_margin(Mg_dL bg, const Mg_dL &target);
  static uint64_t adjusted_isf_tenths(const Mg_dL &bg,
                                      uint64_t base_isf_tenths);
  static Insulin_twentieth
  correction_twentieths_full(uint64_t _x, const Mg_dL &current_bg,
                             const Mg_dL &target_bg, uint64_t base_isf_tenths);
  static Insulin_twentieth
  apply_reverse_correction_twentieths(uint64_t carb, const Mg_dL &current_bg,
                                      const Mg_dL &target_bg,
                                      uint64_t isf_tenths);

  struct SuspendDecision {
    // TYPES
    struct Suspend_None {};

    struct Suspend_Reduce {
      Insulin_twentieth a0;
    };

    struct Suspend_Withhold {};

    using variant_t =
        std::variant<Suspend_None, Suspend_Reduce, Suspend_Withhold>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    SuspendDecision() {}

    explicit SuspendDecision(Suspend_None _v) : v_(_v) {}

    explicit SuspendDecision(Suspend_Reduce _v) : v_(std::move(_v)) {}

    explicit SuspendDecision(Suspend_Withhold _v) : v_(_v) {}

    static SuspendDecision suspend_none() {
      return SuspendDecision(Suspend_None{});
    }

    static SuspendDecision suspend_reduce(Insulin_twentieth a0) {
      return SuspendDecision(Suspend_Reduce{std::move(a0)});
    }

    static SuspendDecision suspend_withhold() {
      return SuspendDecision(Suspend_Withhold{});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P SuspendDecision_rect(P suspend_None, F &&suspend_Reduce,
                                P suspend_Withhold, const SuspendDecision &s) {
    if (std::holds_alternative<SuspendDecision::Suspend_None>(s.v())) {
      return suspend_None;
    } else if (std::holds_alternative<SuspendDecision::Suspend_Reduce>(s.v())) {
      const auto &[i] = std::get<SuspendDecision::Suspend_Reduce>(s.v());
      return suspend_Reduce(i);
    } else {
      return suspend_Withhold;
    }
  }

  template <typename P, typename F>
  static P SuspendDecision_rec(P suspend_None, F &&suspend_Reduce,
                               P suspend_Withhold, const SuspendDecision &s) {
    return SuspendDecision_rect<P>(std::move(suspend_None), suspend_Reduce,
                                   std::move(suspend_Withhold), s);
  }

  static uint64_t predict_bg_drop_tenths(uint64_t iob_twentieths,
                                         uint64_t isf_tenths);
  static uint64_t conservative_cob_rise(const Config &cfg, uint64_t cob_grams);
  static uint64_t
  predicted_eventual_bg_tenths(const Config &cfg, const Mg_dL &current_bg,
                               uint64_t iob_twentieths, uint64_t cob_grams,
                               uint64_t isf_tenths);
  static SuspendDecision
  suspend_check_tenths_with_cob(const Config &cfg, const Mg_dL &current_bg,
                                uint64_t iob_twentieths, uint64_t cob_grams,
                                uint64_t isf_tenths, uint64_t proposed);
  static Insulin_twentieth apply_suspend(uint64_t proposed,
                                         const SuspendDecision &decision);
  static Insulin_twentieth pediatric_max_twentieths(uint64_t weight_kg);
  static Insulin_twentieth cap_pediatric(uint64_t bolus, uint64_t weight_kg);

  struct PrecisionParams {
    uint64_t prec_icr_tenths;
    uint64_t prec_isf_tenths;
    Mg_dL prec_target_bg;
    DIA_minutes prec_dia;
    InsulinType prec_insulin_type;
  };

  static bool prec_params_valid(const PrecisionParams &p);

  struct PrecisionInput {
    Carbs_g pi_carbs_g;
    Mg_dL pi_current_bg;
    Minutes pi_now;
    List<BolusEvent> pi_bolus_history;
    ActivityState pi_activity;
    bool pi_use_sensor_margin;
    FaultStatus pi_fault;
    std::optional<uint64_t> pi_weight_kg;
  };

  static Insulin_twentieth carb_bolus_twentieths(uint64_t carbs_g,
                                                 uint64_t icr_tenths);
  static Insulin_twentieth
  calculate_precision_bolus(const PrecisionInput &input,
                            const PrecisionParams &params);
  static bool time_reasonable(uint64_t now);
  static bool history_extraction_safe(const List<BolusEvent> &events);
  static uint64_t iob_high_threshold(const Config &cfg);
  static bool iob_dangerously_high(uint64_t iob);

  struct PrecisionResult {
    // TYPES
    struct PrecOK {
      Insulin_twentieth a0;
      bool a1;
    };

    struct PrecError {
      uint64_t a0;
    };

    using variant_t = std::variant<PrecOK, PrecError>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    PrecisionResult() {}

    explicit PrecisionResult(PrecOK _v) : v_(std::move(_v)) {}

    explicit PrecisionResult(PrecError _v) : v_(std::move(_v)) {}

    static PrecisionResult precok(Insulin_twentieth a0, bool a1) {
      return PrecisionResult(PrecOK{std::move(a0), a1});
    }

    static PrecisionResult precerror(uint64_t a0) {
      return PrecisionResult(PrecError{a0});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    bool result_modified() const {
      if (std::holds_alternative<PrecError>(this->v())) {
        return false;
      }
      const auto &[_, changed] = std::get<PrecOK>(this->v());
      return changed;
    }

    uint64_t precision_result_code() const {
      if (std::holds_alternative<PrecOK>(this->v())) {
        return 0;
      }
      const auto &[code] = std::get<PrecError>(this->v());
      return code;
    }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &, const bool &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &>
  static P PrecisionResult_rect(F &&precOK, G &&precError,
                                const PrecisionResult &p) {
    if (std::holds_alternative<PrecisionResult::PrecOK>(p.v())) {
      const auto &[i, b] = std::get<PrecisionResult::PrecOK>(p.v());
      return precOK(i, b);
    } else {
      const auto &[n] = std::get<PrecisionResult::PrecError>(p.v());
      return precError(n);
    }
  }

  template <typename P, typename F, typename G>
  static P PrecisionResult_rec(F &&precOK, G &&precError,
                               const PrecisionResult &p) {
    return PrecisionResult_rect<P>(precOK, precError, p);
  }

  static constexpr uint64_t prec_error_invalid_params = 1;
  static constexpr uint64_t prec_error_invalid_input = 2;
  static constexpr uint64_t prec_error_hypo = 3;
  static constexpr uint64_t prec_error_invalid_history = 4;
  static constexpr uint64_t prec_error_invalid_time = 5;
  static constexpr uint64_t prec_error_stacking = 6;
  static constexpr uint64_t prec_error_fault = 7;
  static constexpr uint64_t prec_error_tdd_exceeded = 8;
  static constexpr uint64_t prec_error_iob_high = 9;
  static constexpr uint64_t prec_error_extraction_unsafe = 10;
  static bool bolus_too_soon(uint64_t now, const List<BolusEvent> &history);
  static Insulin_twentieth cap_twentieths(uint64_t t);
  static PrecisionResult
  validated_precision_bolus(const PrecisionInput &input,
                            const PrecisionParams &params);
  static std::optional<Insulin_twentieth>
  prec_result_twentieths(const PrecisionResult &r);

  struct MmolPrecisionInput {
    Carbs_g mpi_carbs_g;
    uint64_t mpi_current_bg_mmol_tenths;
    Minutes mpi_now;
    List<BolusEvent> mpi_bolus_history;
    ActivityState mpi_activity;
    bool mpi_use_sensor_margin;
    FaultStatus mpi_fault;
    std::optional<uint64_t> mpi_weight_kg;
  };

  static uint64_t mmol_tenths_to_mg_dL(uint64_t mmol_tenths);
  static PrecisionInput convert_mmol_input(const MmolPrecisionInput &input);
  static PrecisionResult validated_mmol_bolus(const MmolPrecisionInput &input,
                                              const PrecisionParams &params);
  enum class RoundingMode { ROUNDTWENTIETH, ROUNDTENTH, ROUNDHALF, ROUNDUNIT };

  template <typename P>
  static P RoundingMode_rect(P roundTwentieth, P roundTenth, P roundHalf,
                             P roundUnit, RoundingMode r) {
    switch (r) {
    case RoundingMode::ROUNDTWENTIETH: {
      return roundTwentieth;
    }
    case RoundingMode::ROUNDTENTH: {
      return roundTenth;
    }
    case RoundingMode::ROUNDHALF: {
      return roundHalf;
    }
    case RoundingMode::ROUNDUNIT: {
      return roundUnit;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P RoundingMode_rec(P roundTwentieth, P roundTenth, P roundHalf,
                            P roundUnit, RoundingMode r) {
    return RoundingMode_rect<P>(std::move(roundTwentieth),
                                std::move(roundTenth), std::move(roundHalf),
                                std::move(roundUnit), r);
  }

  static uint64_t round_down_to_increment(uint64_t t, uint64_t increment);
  static Insulin_twentieth apply_rounding(RoundingMode mode, uint64_t t);
  static std::optional<Insulin_twentieth>
  final_delivery(RoundingMode mode, const PrecisionResult &result);

  struct PumpState {
    uint64_t ps_reservoir_twentieths;
    uint64_t ps_basal_rate_hundredths;
    Minutes ps_last_bolus_time;
    bool ps_occlusion_detected;
    uint64_t ps_battery_percent;
  };

  static bool pump_can_deliver(const PumpState &state, uint64_t dose);
  static uint64_t reservoir_after_bolus(const PumpState &state, uint64_t dose);
  static uint64_t option_nat_default(std::optional<uint64_t> x, uint64_t d);
  static bool pump_accepts_result(const PumpState &pump, RoundingMode mode,
                                  const PrecisionResult &r);
  static uint64_t
  pump_reservoir_after_result(const PumpState &pump, RoundingMode mode,
                              const PrecisionResult &r);
  static inline const PrecisionParams witness_prec_params = PrecisionParams{
      100, 500, Mg_dL{100}, UINT64_C(240), InsulinType::INSULIN_HUMALOG};
  static inline const PrecisionInput standard_input = PrecisionInput{
      Grams{60}, Mg_dL{150}, UINT64_C(0), List<BolusEvent>::nil(),
      ActivityState::ACTIVITY_NORMAL, false, FaultStatus::fault_none(),
      std::optional<uint64_t>()};
  static inline const MmolPrecisionInput mmol_input =
      MmolPrecisionInput{Grams{60}, 83, UINT64_C(0), List<BolusEvent>::nil(),
                         ActivityState::ACTIVITY_NORMAL, false,
                         FaultStatus::fault_none(), std::optional<uint64_t>()};
  static inline const PrecisionInput high_iob_input = PrecisionInput{
      Grams{0}, Mg_dL{150}, UINT64_C(100),
      List<BolusEvent>::cons(
          BolusEvent{120, UINT64_C(85)},
          List<BolusEvent>::cons(BolusEvent{100, UINT64_C(80)},
                                 List<BolusEvent>::nil())),
      ActivityState::ACTIVITY_NORMAL, false, FaultStatus::fault_none(),
      std::optional<uint64_t>()};
  static inline const PrecisionInput tdd_exceeded_input = PrecisionInput{
      Grams{60}, Mg_dL{150}, UINT64_C(2000),
      List<BolusEvent>::of(
          {BolusEvent{500, UINT64_C(1800)}, BolusEvent{500, UINT64_C(1500)},
           BolusEvent{500, UINT64_C(1000)}}),
      ActivityState::ACTIVITY_NORMAL, false, FaultStatus::fault_none(),
      std::make_optional<uint64_t>(UINT64_C(70))};
  static inline const PrecisionInput occlusion_input = PrecisionInput{
      Grams{60}, Mg_dL{150}, UINT64_C(120),
      List<BolusEvent>::cons(BolusEvent{40, UINT64_C(100)},
                             List<BolusEvent>::nil()),
      ActivityState::ACTIVITY_NORMAL, false, FaultStatus::fault_occlusion(),
      std::optional<uint64_t>()};
  static inline const PrecisionInput battery_low_input = PrecisionInput{
      Grams{60}, Mg_dL{150}, UINT64_C(120),
      List<BolusEvent>::cons(BolusEvent{40, UINT64_C(100)},
                             List<BolusEvent>::nil()),
      ActivityState::ACTIVITY_NORMAL, false, FaultStatus::fault_batterylow(),
      std::optional<uint64_t>()};
  static inline const PrecisionInput pediatric_capped_input = PrecisionInput{
      Grams{200}, Mg_dL{400}, UINT64_C(0), List<BolusEvent>::nil(),
      ActivityState::ACTIVITY_NORMAL, false, FaultStatus::fault_none(),
      std::make_optional<uint64_t>(UINT64_C(20))};
  static inline const PumpState standard_pump =
      PumpState{2000, 100, UINT64_C(0), false, 80};
  static inline const PumpState low_battery_pump =
      PumpState{2000, 100, UINT64_C(0), false, 4};
  static inline const PrecisionResult standard_result =
      validated_precision_bolus(standard_input, witness_prec_params);
  static inline const PrecisionResult mmol_result =
      validated_mmol_bolus(mmol_input, witness_prec_params);
  static inline const PrecisionResult battery_low_result =
      validated_precision_bolus(battery_low_input, witness_prec_params);
  static inline const PrecisionResult pediatric_result =
      validated_precision_bolus(pediatric_capped_input, witness_prec_params);
  static inline const uint64_t standard_result_code =
      standard_result.precision_result_code();
  static inline const bool standard_modified =
      standard_result.result_modified();
  static inline const uint64_t standard_final_delivery_half =
      option_nat_default(
          final_delivery(RoundingMode::ROUNDHALF, standard_result), 0);
  static inline const bool standard_pump_accepts = pump_accepts_result(
      standard_pump, RoundingMode::ROUNDHALF, standard_result);
  static inline const uint64_t standard_reservoir_after =
      pump_reservoir_after_result(standard_pump, RoundingMode::ROUNDHALF,
                                  standard_result);
  static inline const uint64_t mmol_result_code =
      mmol_result.precision_result_code();
  static inline const uint64_t mmol_final_delivery_tenth = option_nat_default(
      final_delivery(RoundingMode::ROUNDTENTH, mmol_result), 0);
  static inline const uint64_t high_iob_error_code =
      validated_precision_bolus(high_iob_input,
                                witness_prec_params)
          .precision_result_code();
  static inline const uint64_t tdd_error_code =
      validated_precision_bolus(tdd_exceeded_input,
                                witness_prec_params)
          .precision_result_code();
  static inline const uint64_t occlusion_error_code =
      validated_precision_bolus(occlusion_input,
                                witness_prec_params)
          .precision_result_code();
  static inline const uint64_t battery_low_result_code =
      battery_low_result.precision_result_code();
  static inline const bool battery_low_pump_denied = !pump_accepts_result(
      low_battery_pump, RoundingMode::ROUNDHALF, battery_low_result);
  static inline const uint64_t pediatric_result_code =
      pediatric_result.precision_result_code();
  static inline const bool pediatric_modified =
      pediatric_result.result_modified();
  static inline const uint64_t pediatric_final_delivery = option_nat_default(
      final_delivery(RoundingMode::ROUNDTWENTIETH, pediatric_result), 0);
  static inline const bool low_reservoir_blocks =
      FaultStatus::fault_lowreservoir(5).fault_blocks_bolus();
  static inline const bool unknown_fault_blocks =
      FaultStatus::fault_unknown().fault_blocks_bolus();
};
