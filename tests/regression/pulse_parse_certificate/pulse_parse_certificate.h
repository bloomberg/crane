#pragma once
/// @file

#include "crane_fn.h"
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
};

struct PulseParseCertificateCase {
  using Trace = List<bool>;
  using Runs = List<uint64_t>;
  static std::optional<uint64_t> first_true(const List<bool> &xs);
  static std::optional<uint64_t> last_true(const List<bool> &xs);
  static Runs trace_to_runs(const List<bool> &xs);
  static uint64_t pulse_base_from_runs(const List<uint64_t> &rs);
  enum class PulseClass { MARKSHORT, MARKLONG };

  template <typename P>
  static P PulseClass_rect(P markShort, P markLong, PulseClass p) {
    switch (p) {
    case PulseClass::MARKSHORT: {
      return markShort;
    }
    case PulseClass::MARKLONG: {
      return markLong;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P PulseClass_rec(P markShort, P markLong, PulseClass p) {
    return PulseClass_rect<P>(std::move(markShort), std::move(markLong), p);
  }

  static PulseClass classify_run_with_base(uint64_t base, uint64_t n);
  static List<PulseClass> classify_runs_with_base(uint64_t base,
                                                  const List<uint64_t> &rs);
  static bool pulse_class_eqb(PulseClass x, PulseClass y);
  static bool pulse_class_list_eqb(const List<PulseClass> &xs,
                                   const List<PulseClass> &ys);

  struct PulseCertificate {
    std::optional<uint64_t> certificate_first_active;
    std::optional<uint64_t> certificate_last_active;
    Runs certificate_runs;
    uint64_t certificate_base;
    List<PulseClass> certificate_classes;
  };

  static bool
  pulse_parse_certificate_self_consistent(const PulseCertificate &cert);
  static PulseCertificate certify_trace(const List<bool> &xs);
  static inline const Trace sample_trace =
      List<bool>::of({false, true, true, false, true});
  static inline const PulseCertificate sample_certificate =
      certify_trace(sample_trace);
  static inline const bool sample_certificate_consistent =
      pulse_parse_certificate_self_consistent(sample_certificate);
  static inline const uint64_t sample_certificate_base =
      sample_certificate.certificate_base;
  static inline const uint64_t sample_certificate_first_active =
      []() -> uint64_t {
        if (sample_certificate.certificate_first_active.has_value()) {
          const uint64_t &idx = *sample_certificate.certificate_first_active;
          return idx;
        } else {
          return 99;
        }
      }();
  static inline const uint64_t sample_certificate_last_active =
      []() -> uint64_t {
        if (sample_certificate.certificate_last_active.has_value()) {
          const uint64_t &idx = *sample_certificate.certificate_last_active;
          return idx;
        } else {
          return 99;
        }
      }();
  static inline const uint64_t sample_certificate_class_count =
      sample_certificate.certificate_classes.length();
};
