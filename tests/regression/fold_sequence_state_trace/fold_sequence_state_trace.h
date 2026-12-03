#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <crane_real.h>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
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

struct FoldSequenceStateTraceCase {
  using Point = std::pair<Real, Real>;

  struct Line {
    Real A;
    Real B;
    Real C;
  };

  struct Fold {
    // DATA
    Line a0;

    // ACCESSORS
    Fold clone() const { return {a0}; }

    // CREATORS
    static Fold fold_line_ctor(Line a0) { return {std::move(a0)}; }

    Line fold_line() const {
      const auto &[l] = *this;
      return l;
    }

    template <typename P, typename F> P Fold_rec(F &&fold_line_ctor0) const {
      return this->template Fold_rect<P>(fold_line_ctor0);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const Line &>
    P Fold_rect(F &&fold_line_ctor0) const {
      const auto &[l] = *this;
      return fold_line_ctor0(l);
    }
  };

  static inline const Line line_xaxis =
      Line{Real::from_z(INT64_C(0)), Real::from_z(INT64_C(1)),
           Real::from_z(INT64_C(0))};
  static inline const Line line_yaxis =
      Line{Real::from_z(INT64_C(1)), Real::from_z(INT64_C(0)),
           Real::from_z(INT64_C(0))};
  static inline const Point point_O =
      std::make_pair(Real::from_z(INT64_C(0)), Real::from_z(INT64_C(0)));
  static inline const Point point_X =
      std::make_pair(Real::from_z(INT64_C(1)), Real::from_z(INT64_C(0)));
  static inline const Point point_diag =
      std::make_pair(Real::from_z(INT64_C(1)), Real::from_z(INT64_C(1)));
  static Line line_through(std::pair<Real, Real> p1, std::pair<Real, Real> p2);
  static Line perp_bisector(std::pair<Real, Real> p1, std::pair<Real, Real> p2);
  static Line perp_through(std::pair<Real, Real> p, const Line &l);
  static Fold fold_O1(std::pair<Real, Real> p1, std::pair<Real, Real> p2);
  static Fold fold_O2(std::pair<Real, Real> p1, std::pair<Real, Real> p2);
  static Fold fold_O4(std::pair<Real, Real> p, const Line &l);

  struct FoldStep {
    // TYPES
    struct FS_O1 {
      Point a0;
      Point a1;
    };

    struct FS_O2 {
      Point a0;
      Point a1;
    };

    struct FS_O4 {
      Point a0;
      Line a1;
    };

    using variant_t = std::variant<FS_O1, FS_O2, FS_O4>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    FoldStep() {}

    explicit FoldStep(FS_O1 _v) : v_(std::move(_v)) {}

    explicit FoldStep(FS_O2 _v) : v_(std::move(_v)) {}

    explicit FoldStep(FS_O4 _v) : v_(std::move(_v)) {}

    static FoldStep fs_o1(Point a0, Point a1) {
      return FoldStep(FS_O1{std::move(a0), std::move(a1)});
    }

    static FoldStep fs_o2(Point a0, Point a1) {
      return FoldStep(FS_O2{std::move(a0), std::move(a1)});
    }

    static FoldStep fs_o4(Point a0, Line a1) {
      return FoldStep(FS_O4{std::move(a0), std::move(a1)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    Line execute_fold_step() const {
      if (std::holds_alternative<FS_O1>(this->v())) {
        const auto &[p1, p2] = std::get<FS_O1>(this->v());
        return fold_O1(p1, p2).fold_line();
      } else if (std::holds_alternative<FS_O2>(this->v())) {
        const auto &[p1, p2] = std::get<FS_O2>(this->v());
        return fold_O2(p1, p2).fold_line();
      } else {
        const auto &[p, l] = std::get<FS_O4>(this->v());
        return fold_O4(p, l).fold_line();
      }
    }
  };

  template <typename P, typename F, typename G, typename H>
    requires std::is_invocable_r_v<P, F &, const std::pair<Real, Real> &,
                                   const std::pair<Real, Real> &> &&
             std::is_invocable_r_v<P, G &, const std::pair<Real, Real> &,
                                   const std::pair<Real, Real> &> &&
             std::is_invocable_r_v<P, H &, const std::pair<Real, Real> &,
                                   const Line &>
  static P FoldStep_rect(F &&fS_O1, G &&fS_O2, H &&fS_O4, const FoldStep &f) {
    if (std::holds_alternative<FoldStep::FS_O1>(f.v())) {
      const auto &[p, p0] = std::get<FoldStep::FS_O1>(f.v());
      return fS_O1(p, p0);
    } else if (std::holds_alternative<FoldStep::FS_O2>(f.v())) {
      const auto &[p, p0] = std::get<FoldStep::FS_O2>(f.v());
      return fS_O2(p, p0);
    } else {
      const auto &[p, l] = std::get<FoldStep::FS_O4>(f.v());
      return fS_O4(p, l);
    }
  }

  template <typename P, typename F, typename G, typename H>
  static P FoldStep_rec(F &&fS_O1, G &&fS_O2, H &&fS_O4, const FoldStep &f) {
    return FoldStep_rect<P>(fS_O1, fS_O2, fS_O4, f);
  }

  using FoldSequence = List<FoldStep>;

  struct ConstructionState {
    List<Point> state_points;
    List<Line> state_lines;
  };

  static inline const ConstructionState initial_state = ConstructionState{
      List<std::pair<Real, Real>>::cons(
          point_O, List<std::pair<Real, Real>>::cons(
                       point_X, List<std::pair<Real, Real>>::nil())),
      List<Line>::cons(line_xaxis,
                       List<Line>::cons(line_yaxis, List<Line>::nil()))};
  static ConstructionState add_fold_to_state(const ConstructionState &st,
                                             const FoldStep &step);
  static ConstructionState execute_sequence(ConstructionState st,
                                            const List<FoldStep> &seq);
  [[gnu::used]] static inline const FoldSequence sample_sequence =
      List<FoldStep>::of({FoldStep::fs_o1(point_O, point_diag),
                          FoldStep::fs_o2(point_O, point_X),
                          FoldStep::fs_o4(point_diag, line_xaxis)});
  static inline const ConstructionState sample_final_state =
      execute_sequence(initial_state, sample_sequence);
  static uint64_t line_count_after_sample_sequence(ConstructionState st);
  static inline const uint64_t sample_sequence_length =
      sample_sequence.length();
  static inline const uint64_t sample_line_count =
      line_count_after_sample_sequence(initial_state);
  static inline const uint64_t sample_point_count =
      sample_final_state.state_points.length();
  static inline const bool sample_lines_nonempty =
      !(sample_line_count == UINT64_C(0));
  static inline const bool sample_has_expected_lines =
      sample_line_count == UINT64_C(5);
};
