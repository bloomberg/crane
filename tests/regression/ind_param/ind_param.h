#pragma once
/// @file

#include <concepts>
#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

template <typename M>
concept Container = requires {
  typename M::elem;
  typename M::t;
  { M::size(std::declval<typename M::t>()) } -> std::same_as<uint64_t>;
};

struct IndParam {
  template <Container C> struct Wrapper {
    using wrapped = typename C::t;

    struct result {
      // TYPES
      struct Ok {
        typename C::t a0;
      };

      struct Err {
        uint64_t a0;
      };

      using variant_t = std::variant<Ok, Err>;

    private:
      // DATA
      variant_t v_;

    public:
      // CREATORS
      result() {}

      explicit result(Ok _v) : v_(std::move(_v)) {}

      explicit result(Err _v) : v_(std::move(_v)) {}

      static result ok(typename C::t a0) { return result(Ok{std::move(a0)}); }

      static result err(uint64_t a0) { return result(Err{a0}); }

      // MANIPULATORS
      inline variant_t &v_mut() { return v_; }

      // ACCESSORS
      const variant_t &v() const { return v_; }
    };

    template <typename T1, typename F0, typename F1>
      requires std::is_invocable_r_v<T1, F0 &, const typename C::t &> &&
               std::is_invocable_r_v<T1, F1 &, const uint64_t &>
    static T1 result_rect(F0 &&f, F1 &&f0, const result &r) {
      if (std::holds_alternative<typename result::Ok>(r.v())) {
        const auto &[t0] = std::get<typename result::Ok>(r.v());
        return f(t0);
      } else {
        const auto &[n] = std::get<typename result::Err>(r.v());
        return f0(n);
      }
    }

    template <typename T1, typename F0, typename F1>
    static T1 result_rec(F0 &&f, F1 &&f0, const result &r) {
      return result_rect<T1>(f, f0, r);
    }

    static result make_single(typename C::elem e) {
      return result::ok(C::t::single(std::move(e)));
    }

    static result make_pair(typename C::elem e1, typename C::elem e2) {
      return result::ok(C::t::pair(std::move(e1), std::move(e2)));
    }

    static uint64_t get_size(const result &r) {
      if (std::holds_alternative<typename result::Ok>(r.v())) {
        const auto &[c] = std::get<typename result::Ok>(r.v());
        return C::size(c);
      } else {
        return 0;
      }
    }

    static const result &empty_result() {
      static const result v = result::ok(C::t::empty());
      return v;
    }

    static const result &error_result() {
      static const result v = result::err(UINT64_C(404));
      return v;
    }
  };

  struct NatContainer {
    using elem = uint64_t;

    struct t {
      // TYPES
      struct Empty {};

      struct Single {
        elem a0;
      };

      struct Pair {
        elem a0;
        elem a1;
      };

      using variant_t = std::variant<Empty, Single, Pair>;

    private:
      // DATA
      variant_t v_;

    public:
      // CREATORS
      t() {}

      explicit t(Empty _v) : v_(_v) {}

      explicit t(Single _v) : v_(std::move(_v)) {}

      explicit t(Pair _v) : v_(std::move(_v)) {}

      static t empty() { return t(Empty{}); }

      static t single(elem a0) { return t(Single{std::move(a0)}); }

      static t pair(elem a0, elem a1) {
        return t(Pair{std::move(a0), std::move(a1)});
      }

      // MANIPULATORS
      inline variant_t &v_mut() { return v_; }

      // ACCESSORS
      const variant_t &v() const { return v_; }
    };

    template <typename P, typename F1, typename F2>
      requires std::is_invocable_r_v<P, F1 &, const uint64_t &> &&
               std::is_invocable_r_v<P, F2 &, const uint64_t &,
                                     const uint64_t &>
    static P t_rect(P f, F1 &&f0, F2 &&f1, const t &t0) {
      if (std::holds_alternative<t::Empty>(t0.v())) {
        return f;
      } else if (std::holds_alternative<t::Single>(t0.v())) {
        const auto &[e] = std::get<t::Single>(t0.v());
        return f0(e);
      } else {
        const auto &[e, e0] = std::get<t::Pair>(t0.v());
        return f1(e, e0);
      }
    }

    template <typename P, typename F1, typename F2>
    static P t_rec(P f, F1 &&f0, F2 &&f1, const t &t0) {
      return t_rect<P>(std::move(f), f0, f1, t0);
    }

    static uint64_t size(const t &c);
  };

  using NatWrapper = Wrapper<NatContainer>;
  static inline const NatWrapper::result test_single =
      NatWrapper::make_single(UINT64_C(42));
  static inline const NatWrapper::result test_pair =
      NatWrapper::make_pair(UINT64_C(1), UINT64_C(2));
  static inline const uint64_t test_size_single =
      NatWrapper::get_size(test_single);
  static inline const uint64_t test_size_pair = NatWrapper::get_size(test_pair);
  static inline const uint64_t test_error =
      NatWrapper::get_size(NatWrapper::error_result());
};
