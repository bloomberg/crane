#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <crane_real.h>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations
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
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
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

    template <typename P, typename F0> P Fold_rec(F0 &&f) const {
      return this->template Fold_rect<P>(f);
    }

    template <typename P, typename F0>
      requires std::is_invocable_r_v<P, F0 &, const Line &>
    P Fold_rect(F0 &&f) const {
      const auto &[l] = *this;
      return f(l);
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
      if (std::holds_alternative<FoldStep::FS_O1>(this->v())) {
        const auto &[p1, p2] = std::get<FoldStep::FS_O1>(this->v());
        return fold_O1(p1, p2).fold_line();
      } else if (std::holds_alternative<FoldStep::FS_O2>(this->v())) {
        const auto &[p1, p2] = std::get<FoldStep::FS_O2>(this->v());
        return fold_O2(p1, p2).fold_line();
      } else {
        const auto &[p, l] = std::get<FoldStep::FS_O4>(this->v());
        return fold_O4(p, l).fold_line();
      }
    }
  };

  template <typename P, typename F0, typename F1, typename F2>
    requires std::is_invocable_r_v<P, F0 &, const std::pair<Real, Real> &,
                                   const std::pair<Real, Real> &> &&
             std::is_invocable_r_v<P, F1 &, const std::pair<Real, Real> &,
                                   const std::pair<Real, Real> &> &&
             std::is_invocable_r_v<P, F2 &, const std::pair<Real, Real> &,
                                   const Line &>
  static P FoldStep_rect(F0 &&f, F1 &&f0, F2 &&f1, const FoldStep &f2) {
    if (std::holds_alternative<FoldStep::FS_O1>(f2.v())) {
      const auto &[p, p0] = std::get<FoldStep::FS_O1>(f2.v());
      return f(p, p0);
    } else if (std::holds_alternative<FoldStep::FS_O2>(f2.v())) {
      const auto &[p, p0] = std::get<FoldStep::FS_O2>(f2.v());
      return f0(p, p0);
    } else {
      const auto &[p, l] = std::get<FoldStep::FS_O4>(f2.v());
      return f1(p, l);
    }
  }

  template <typename P, typename F0, typename F1, typename F2>
  static P FoldStep_rec(F0 &&f, F1 &&f0, F2 &&f1, const FoldStep &f2) {
    return FoldStep_rect<P>(f, f0, f1, f2);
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
  [[gnu::used]] static inline const FoldSequence sample_sequence = List<
      FoldStep>::cons(
      FoldStep::fs_o1(point_O, point_diag),
      List<FoldStep>::cons(
          FoldStep::fs_o2(point_O, point_X),
          List<FoldStep>::cons(FoldStep::fs_o4(point_diag, line_xaxis),
                               List<FoldStep>::nil())));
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
