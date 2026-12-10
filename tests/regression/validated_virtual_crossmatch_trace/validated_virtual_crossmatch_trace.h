#pragma once
/// @file

#include "crane_fn.h"
#include "saturating.h"
#include "small_vector.h"
#include <algorithm>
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

struct Bool {
  static bool bool_dec(bool b1, bool b2);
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

struct ValidatedVirtualCrossmatchTraceCase {
  enum class HLALocus { LOCUS_A, LOCUS_B, LOCUS_DR };

  template <typename P>
  static P HLALocus_rect(P locus_A, P locus_B, P locus_DR, HLALocus h) {
    switch (h) {
    case HLALocus::LOCUS_A: {
      return locus_A;
    }
    case HLALocus::LOCUS_B: {
      return locus_B;
    }
    case HLALocus::LOCUS_DR: {
      return locus_DR;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P HLALocus_rec(P locus_A, P locus_B, P locus_DR, HLALocus h) {
    return HLALocus_rect<P>(std::move(locus_A), std::move(locus_B),
                            std::move(locus_DR), h);
  }

  static bool hla_locus_eq_dec(HLALocus x, HLALocus y);

  struct HLAAllele {
    HLALocus hla_locus;
    uint64_t hla_group;
  };

  static bool hla_allele_eq_dec(const HLAAllele &x, const HLAAllele &y);
  static bool hla_allele_eqb(const HLAAllele &x, const HLAAllele &y);

  struct HLATyping {
    List<HLAAllele> hla_typed_alleles;
  };

  struct HLAEpitope {
    uint64_t epitope_id;
    HLALocus epitope_locus;
    bool epitope_immunogenic;
  };

  static bool epitope_eq_dec(const HLAEpitope &x, const HLAEpitope &y);
  static bool epitope_eqb(const HLAEpitope &x, const HLAEpitope &y);
  [[gnu::used]] static inline const HLAEpitope eplet_62GE =
      HLAEpitope{62, HLALocus::LOCUS_A, true};
  [[gnu::used]] static inline const HLAEpitope eplet_65QIA =
      HLAEpitope{65, HLALocus::LOCUS_A, true};
  [[gnu::used]] static inline const HLAEpitope eplet_142T =
      HLAEpitope{142, HLALocus::LOCUS_B, true};
  [[gnu::used]] static inline const HLAEpitope eplet_77N =
      HLAEpitope{77, HLALocus::LOCUS_DR, true};
  static List<HLAEpitope> allele_epitopes(const HLAAllele &a);
  static List<HLAEpitope> typing_epitopes(const HLATyping &t);
  static List<HLAEpitope> epitope_dedup(const List<HLAEpitope> &l);

  struct EpitopeAntibody {
    HLAEpitope ab_epitope;
    uint64_t ab_mfi;
    bool ab_complement_fixing;
  };

  struct VirtualXMProfile {
    List<EpitopeAntibody> vxm_epitope_abs;
    uint64_t vxm_current_pra;
    uint64_t vxm_peak_pra;
    uint64_t vxm_sensitization_events;
  };

  struct MFIThresholdConfig {
    uint64_t mfi_cfg_negative;
    uint64_t mfi_cfg_weak_positive;
    uint64_t mfi_cfg_moderate;
    uint64_t mfi_cfg_strong;
    uint64_t mfi_cfg_lab_id;
    bool mfi_cfg_validated;
  };

  static bool mfi_config_valid(const MFIThresholdConfig &cfg);
  static inline const MFIThresholdConfig example_luminex_thresholds =
      MFIThresholdConfig{1000, 3000, 8000, 12000, 1, true};

  struct ValidatedMFIConfig {
    MFIThresholdConfig vmc_config;
  };

  static inline const ValidatedMFIConfig validated_luminex =
      ValidatedMFIConfig{example_luminex_thresholds};
  enum class MFIStrength {
    MFI_NEGATIVE,
    MFI_WEAKPOSITIVE,
    MFI_MODERATE,
    MFI_STRONG,
    MFI_VERYSTRONG
  };

  template <typename P>
  static P MFIStrength_rect(P mFI_Negative, P mFI_WeakPositive, P mFI_Moderate,
                            P mFI_Strong, P mFI_VeryStrong, MFIStrength m) {
    switch (m) {
    case MFIStrength::MFI_NEGATIVE: {
      return mFI_Negative;
    }
    case MFIStrength::MFI_WEAKPOSITIVE: {
      return mFI_WeakPositive;
    }
    case MFIStrength::MFI_MODERATE: {
      return mFI_Moderate;
    }
    case MFIStrength::MFI_STRONG: {
      return mFI_Strong;
    }
    case MFIStrength::MFI_VERYSTRONG: {
      return mFI_VeryStrong;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P MFIStrength_rec(P mFI_Negative, P mFI_WeakPositive, P mFI_Moderate,
                           P mFI_Strong, P mFI_VeryStrong, MFIStrength m) {
    return MFIStrength_rect<P>(std::move(mFI_Negative),
                               std::move(mFI_WeakPositive),
                               std::move(mFI_Moderate), std::move(mFI_Strong),
                               std::move(mFI_VeryStrong), m);
  }

  static MFIStrength classify_mfi_with_config(const MFIThresholdConfig &cfg,
                                              uint64_t mfi);
  static MFIStrength classify_mfi_safe(const ValidatedMFIConfig &vcfg,
                                       uint64_t mfi);
  static constexpr uint64_t mfi_negative_threshold = 1000;
  static uint64_t max_dsa_mfi(const VirtualXMProfile &recipient,
                              const HLATyping &donor);
  static bool has_complement_fixing_dsa(const VirtualXMProfile &recipient,
                                        const HLATyping &donor);
  enum class VirtualXMResult {
    VXM_NEGATIVE,
    VXM_WEAKPOSITIVE,
    VXM_POSITIVE,
    VXM_STRONGPOSITIVE
  };

  template <typename P>
  static P VirtualXMResult_rect(P vXM_Negative, P vXM_WeakPositive,
                                P vXM_Positive, P vXM_StrongPositive,
                                VirtualXMResult v) {
    switch (v) {
    case VirtualXMResult::VXM_NEGATIVE: {
      return vXM_Negative;
    }
    case VirtualXMResult::VXM_WEAKPOSITIVE: {
      return vXM_WeakPositive;
    }
    case VirtualXMResult::VXM_POSITIVE: {
      return vXM_Positive;
    }
    case VirtualXMResult::VXM_STRONGPOSITIVE: {
      return vXM_StrongPositive;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P VirtualXMResult_rec(P vXM_Negative, P vXM_WeakPositive,
                               P vXM_Positive, P vXM_StrongPositive,
                               VirtualXMResult v) {
    return VirtualXMResult_rect<P>(
        std::move(vXM_Negative), std::move(vXM_WeakPositive),
        std::move(vXM_Positive), std::move(vXM_StrongPositive), v);
  }

  static VirtualXMResult
  virtual_crossmatch_safe(const ValidatedMFIConfig &vcfg,
                          const VirtualXMProfile &recipient,
                          const HLATyping &donor);
  enum class TransplantAcceptability {
    ACCEPTABLE,
    ACCEPTABLE_WITH_DESENSITIZATION,
    UNACCEPTABLE_HIGH_RISK,
    ABSOLUTE_CONTRAINDICATION
  };

  template <typename P>
  static P TransplantAcceptability_rect(
      P acceptable, P acceptable_With_Desensitization, P unacceptable_High_Risk,
      P absolute_Contraindication, TransplantAcceptability t) {
    switch (t) {
    case TransplantAcceptability::ACCEPTABLE: {
      return acceptable;
    }
    case TransplantAcceptability::ACCEPTABLE_WITH_DESENSITIZATION: {
      return acceptable_With_Desensitization;
    }
    case TransplantAcceptability::UNACCEPTABLE_HIGH_RISK: {
      return unacceptable_High_Risk;
    }
    case TransplantAcceptability::ABSOLUTE_CONTRAINDICATION: {
      return absolute_Contraindication;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P TransplantAcceptability_rec(
      P acceptable, P acceptable_With_Desensitization, P unacceptable_High_Risk,
      P absolute_Contraindication, TransplantAcceptability t) {
    return TransplantAcceptability_rect<P>(
        std::move(acceptable), std::move(acceptable_With_Desensitization),
        std::move(unacceptable_High_Risk), std::move(absolute_Contraindication),
        t);
  }

  static TransplantAcceptability
  transplant_acceptability(VirtualXMResult vxm, bool complement_fixing_dsa);
  static TransplantAcceptability
  full_virtual_crossmatch_safe(const ValidatedMFIConfig &vcfg,
                               const VirtualXMProfile &recipient,
                               const HLATyping &donor);
  enum class TestConfidence {
    CONFIDENCE_HIGH,
    CONFIDENCE_MEDIUM,
    CONFIDENCE_LOW
  };

  template <typename P>
  static P TestConfidence_rect(P confidence_High, P confidence_Medium,
                               P confidence_Low, TestConfidence t) {
    switch (t) {
    case TestConfidence::CONFIDENCE_HIGH: {
      return confidence_High;
    }
    case TestConfidence::CONFIDENCE_MEDIUM: {
      return confidence_Medium;
    }
    case TestConfidence::CONFIDENCE_LOW: {
      return confidence_Low;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P TestConfidence_rec(P confidence_High, P confidence_Medium,
                              P confidence_Low, TestConfidence t) {
    return TestConfidence_rect<P>(std::move(confidence_High),
                                  std::move(confidence_Medium),
                                  std::move(confidence_Low), t);
  }

  enum class CrossmatchResult {
    XM_COMPATIBLE,
    XM_INCOMPATIBLE,
    XM_INCONCLUSIVE,
    XM_NOT_DONE
  };

  template <typename P>
  static P CrossmatchResult_rect(P xM_Compatible, P xM_Incompatible,
                                 P xM_Inconclusive, P xM_Not_Done,
                                 CrossmatchResult c) {
    switch (c) {
    case CrossmatchResult::XM_COMPATIBLE: {
      return xM_Compatible;
    }
    case CrossmatchResult::XM_INCOMPATIBLE: {
      return xM_Incompatible;
    }
    case CrossmatchResult::XM_INCONCLUSIVE: {
      return xM_Inconclusive;
    }
    case CrossmatchResult::XM_NOT_DONE: {
      return xM_Not_Done;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P CrossmatchResult_rec(P xM_Compatible, P xM_Incompatible,
                                P xM_Inconclusive, P xM_Not_Done,
                                CrossmatchResult c) {
    return CrossmatchResult_rect<P>(
        std::move(xM_Compatible), std::move(xM_Incompatible),
        std::move(xM_Inconclusive), std::move(xM_Not_Done), c);
  }

  struct CrossmatchWithUncertainty {
    CrossmatchResult xmu_result;
    uint64_t xmu_method;
    TestConfidence xmu_confidence;
  };

  static bool safe_to_release(const CrossmatchWithUncertainty &xm);

  struct SafeTransfusionOrder {
    uint64_t sto_recipient_id;
    uint64_t sto_product_id;
    bool sto_compatibility_check;
    CrossmatchWithUncertainty sto_crossmatch;
    uint64_t sto_sample_collection_time;
    uint64_t sto_authorized_by;
    bool sto_emergency_release;
  };

  static bool order_sample_valid(uint64_t collection_time,
                                 uint64_t current_time);
  static bool transfusion_order_authorized(const SafeTransfusionOrder &order,
                                           uint64_t current_time);
  static std::optional<SafeTransfusionOrder> create_safe_transfusion_order(
      uint64_t recipient_id, uint64_t product_id, bool compat_result,
      const CrossmatchWithUncertainty &xm, uint64_t sample_time,
      uint64_t current_time, uint64_t authorizer, bool is_emergency);
  static inline const HLATyping donor_hla = HLATyping{List<HLAAllele>::of(
      {HLAAllele{HLALocus::LOCUS_A, 2}, HLAAllele{HLALocus::LOCUS_A, 3},
       HLAAllele{HLALocus::LOCUS_B, 7}, HLAAllele{HLALocus::LOCUS_DR, 4}})};
  static inline const VirtualXMProfile weak_profile = VirtualXMProfile{
      List<EpitopeAntibody>::cons(
          EpitopeAntibody{eplet_65QIA, 2500, false},
          List<EpitopeAntibody>::cons(EpitopeAntibody{eplet_77N, 800, false},
                                      List<EpitopeAntibody>::nil())),
      32, 40, 2};
  static inline const VirtualXMProfile strong_profile = VirtualXMProfile{
      List<EpitopeAntibody>::cons(
          EpitopeAntibody{eplet_65QIA, 9000, true},
          List<EpitopeAntibody>::cons(EpitopeAntibody{eplet_142T, 6000, false},
                                      List<EpitopeAntibody>::nil())),
      95, 98, 5};
  static inline const CrossmatchWithUncertainty good_crossmatch =
      CrossmatchWithUncertainty{CrossmatchResult::XM_COMPATIBLE, 1,
                                TestConfidence::CONFIDENCE_HIGH};
  static inline const CrossmatchWithUncertainty bad_crossmatch =
      CrossmatchWithUncertainty{CrossmatchResult::XM_INCOMPATIBLE, 1,
                                TestConfidence::CONFIDENCE_HIGH};
  static bool risk_acceptable(TransplantAcceptability a);
  static inline const bool sample_virtual_zero_negative = []() {
    switch (classify_mfi_safe(validated_luminex, 0)) {
    case MFIStrength::MFI_NEGATIVE: {
      return true;
    }
    default: {
      return false;
    }
    }
  }();
  static inline const uint64_t sample_dedup_count =
      epitope_dedup(typing_epitopes(donor_hla)).length();
  static inline const bool sample_weak_acceptability = []() {
    switch (full_virtual_crossmatch_safe(validated_luminex, weak_profile,
                                         donor_hla)) {
    case TransplantAcceptability::ACCEPTABLE_WITH_DESENSITIZATION: {
      return true;
    }
    default: {
      return false;
    }
    }
  }();
  static inline const bool sample_strong_absolute_contra = []() {
    switch (full_virtual_crossmatch_safe(validated_luminex, strong_profile,
                                         donor_hla)) {
    case TransplantAcceptability::ABSOLUTE_CONTRAINDICATION: {
      return true;
    }
    default: {
      return false;
    }
    }
  }();
  static inline const bool sample_strong_has_complement_fixing_dsa =
      has_complement_fixing_dsa(strong_profile, donor_hla);
  static inline const uint64_t sample_strong_max_mfi =
      max_dsa_mfi(strong_profile, donor_hla);
  static inline const uint64_t sample_lab_id =
      validated_luminex.vmc_config.mfi_cfg_lab_id;
  static inline const bool sample_order_created = []() -> bool {
    auto _cs = create_safe_transfusion_order(
        100, 200, risk_acceptable(full_virtual_crossmatch_safe(
                      validated_luminex, weak_profile, donor_hla)),
        good_crossmatch, 0, 1000, 77, false);
    return _cs.has_value();
  }();
  static inline const bool sample_order_blocked = []() -> bool {
    auto _cs = create_safe_transfusion_order(
        100, 201, risk_acceptable(full_virtual_crossmatch_safe(
                      validated_luminex, strong_profile, donor_hla)),
        bad_crossmatch, 0, 1000, 77, false);
    return !_cs.has_value();
  }();
  static inline const bool sample_authorized_order_stays_authorized =
      []() -> bool {
        auto _cs = create_safe_transfusion_order(
            100, 202, true, good_crossmatch, 100, 200, 88, false);
        if (_cs.has_value()) {
          const SafeTransfusionOrder &order = *_cs;
          return transfusion_order_authorized(order, 200);
        } else {
          return false;
        }
      }();
};
