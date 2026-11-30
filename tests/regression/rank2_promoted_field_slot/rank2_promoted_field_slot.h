#pragma once
/// @file
/// A handler at a type mentioning a class's `Type` field, passed where a
/// quantifier is expected, from a scope whose own type never names the
/// instance (Vellvm's `fused_intrinsic`).  `memM_interp` is eta-expanded
/// into a type abstraction at `handle`'s parameter, `forall T, memM T -> stateT
/// state option T`, whose `state` is `PrimsV`'s field; `fused`'s type hides
/// `state`
/// behind `FusedS`, so nothing in its scope says which instance `state`
/// belongs to, and the generic lambda must not spell it as the file-scope
/// `state` alias.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include "shared_block.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

template <typename I>
concept Params = requires {
  typename I::key;
} && (requires {
  {
    I::key0()
  }
  -> std::convertible_to<typename I::key>;
} || requires {
  {
    I::key0
  }
  -> std::convertible_to<typename I::key>;
});
template <typename I>
concept St = requires {
  typename I::state;
  {
    I::touch(std::declval<typename I::state>())
  } -> std::convertible_to<typename I::state>;
} && (requires {
  {
    I::initial()
  }
  -> std::convertible_to<typename I::state>;
} || requires {
  {
    I::initial
  }
  -> std::convertible_to<typename I::state>;
});
template <typename I>
concept Prims = requires {
  typename I::mm_state;
  { I::cost() } -> std::convertible_to<uint64_t>;
};

struct Rank2PromotedFieldSlot {
  using key = crane::obj;
  template <typename s, template <typename> class m, typename a>
  using stateT = crane::fn<m<std::pair<s, a>>(s)>;
  using state = crane::obj;

  template <typename S, typename X> struct memS {
    // TYPES
    struct Mret {
      X a0;
    };

    struct Mget {
      crane::fn<memS<S, X>(S)> a0;
    };

    struct Mput {
      S a0;
      std::shared_ptr<memS<S, X>> a1;
    };

    struct Mfail {};

    using variant_t = std::variant<Mret, Mget, Mput, Mfail>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    memS() {}

    explicit memS(Mret _v) : v_(std::move(_v)) {}

    explicit memS(Mget _v) : v_(std::move(_v)) {}

    explicit memS(Mput _v) : v_(std::move(_v)) {}

    explicit memS(Mfail _v) : v_(_v) {}

    template <typename CraneU0, typename CraneU1>
    memS(const memS<CraneU0, CraneU1> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename memS<CraneU0, CraneU1>::Mret>(
                    _other.v())) {
              const auto &[a0] =
                  std::get<typename memS<CraneU0, CraneU1>::Mret>(_other.v());
              return Mret{[&]() -> X {
                if constexpr (crane_convertible<X, const CraneU1 &>) {
                  return crane_convert<X>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else if (
                std::holds_alternative<typename memS<CraneU0, CraneU1>::Mget>(
                    _other.v())) {
              const auto &[a0] =
                  std::get<typename memS<CraneU0, CraneU1>::Mget>(_other.v());
              return Mget{crane_convert<crane::fn<memS<S, X>(S)>>(a0)};
            } else if (
                std::holds_alternative<typename memS<CraneU0, CraneU1>::Mput>(
                    _other.v())) {
              const auto &[a0, a1] =
                  std::get<typename memS<CraneU0, CraneU1>::Mput>(_other.v());
              return Mput{
                  [&]() -> S {
                    if constexpr (crane_convertible<S, const CraneU0 &>) {
                      return crane_convert<S>(a0);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  (a1 ? std::make_shared<memS<S, X>>(
                            crane_convert<memS<S, X>>(*a1))
                      : nullptr)};
            } else {
              return Mfail{};
            }
          }()) {}

    static memS<S, X> mret(X a0) { return memS<S, X>(Mret{std::move(a0)}); }

    static memS<S, X> mget(crane::fn<memS<S, X>(S)> a0) {
      return memS<S, X>(Mget{std::move(a0)});
    }

    static memS<S, X> mput(S a0, crane::shared_child_slot<memS<S, X>> a1) {
      return memS<S, X>(Mput{std::move(a0), a1.take()});
    }

    static memS<S, X> mfail() { return memS<S, X>(Mfail{}); }

    // MANIPULATORS
    ~memS() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<memS<S, X>> {
        if (auto *_alt = std::get_if<Mput>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<memS<S, X>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    memS(const memS &) = default;
    memS &operator=(const memS &) = default;
    memS(memS &&) = default;
    memS &operator=(memS &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename T2, typename T3>
  static T3 memS_rect(
      const std::type_identity_t<crane::fn<T3(T2)>> &f,
      const std::type_identity_t<
          crane::fn<T3(crane::fn<memS<T1, T2>(T1)>, crane::fn<T3(T1)>)>> &f0,
      const std::type_identity_t<crane::fn<T3(T1, memS<T1, T2>, T3)>> &f1,
      T3 f2, const memS<T1, T2> &m) {
    if (std::holds_alternative<typename memS<T1, T2>::Mret>(m.v())) {
      const auto &[a0] = std::get<typename memS<T1, T2>::Mret>(m.v());
      return f(a0);
    } else if (std::holds_alternative<typename memS<T1, T2>::Mget>(m.v())) {
      const auto &[a0] = std::get<typename memS<T1, T2>::Mget>(m.v());
      return f0(a0, [=, a0 = a0, f = f, f0 = f0, f1 = f1, f2 = std::move(f2)](
                        const T1 &y) {
                      return memS_rect<T1, T2, T3>(f, f0, f1, f2, a0(y));
                    });
    } else if (std::holds_alternative<typename memS<T1, T2>::Mput>(m.v())) {
      const auto &[a0, a1] = std::get<typename memS<T1, T2>::Mput>(m.v());
      return f1(a0, *a1, memS_rect<T1, T2, T3>(f, f0, f1, std::move(f2), *a1));
    } else {
      return f2;
    }
  }

  template <typename T1, typename T2, typename T3, typename F0, typename F1,
            typename F2>
  static T3 memS_rec(F0 &&f, F1 &&f0, F2 &&f1, T3 f2, const memS<T1, T2> &m) {
    return memS_rect<T1, T2, T3>(f, f0, f1, std::move(f2), m);
  }

  template <typename state, typename x> using memM = memS<state, x>;

  template <typename key> struct StateV {
    key mem;
    uint64_t ticks;
  };

  template <Params _tcI0> struct StV {
    using key = typename _tcI0::key;
    using state = StateV<typename _tcI0::key>;

    static StateV<typename _tcI0::key> initial() {
      return StateV<typename _tcI0::key>{_tcI0::key0(), UINT64_C(0)};
    }

    static StateV<typename _tcI0::key> touch(StateV<typename _tcI0::key> s) {
      return StateV<typename _tcI0::key>{s.mem, (s.ticks + 1)};
    }
  };

  template <Params _tcI0> struct PrimsV {
    using mm_state = StV<_tcI0>;
    using key = typename _tcI0::key;
    using state = typename mm_state::state;

    constexpr static uint64_t cost() { return 1; }
  };

  struct Mem {
    /// @tparam _tcI0 instance of class Params
    template <Params _tcI0, typename T1>
    static stateT<StateV<typename _tcI0::key>, std::optional, T1>
    memM_interp(memM<typename PrimsV<_tcI0>::mm_state::state, T1> m) {
      return [=, m = std::move(m)](const StateV<typename _tcI0::key> &x)
          -> std::optional<std::pair<StateV<typename _tcI0::key>, T1>> {
        if (std::holds_alternative<typename memS<
                typename PrimsV<_tcI0>::mm_state::state, T1>::Mret>(m.v())) {
          const auto &[a0] = std::get<
              typename memS<typename PrimsV<_tcI0>::mm_state::state, T1>::Mret>(
              m.v());
          return std::make_optional<std::pair<StateV<typename _tcI0::key>, T1>>(
              std::make_pair(x, a0));
        } else if (
            std::holds_alternative<typename memS<
                typename PrimsV<_tcI0>::mm_state::state, T1>::Mget>(m.v())) {
          const auto &[a0] = std::get<
              typename memS<typename PrimsV<_tcI0>::mm_state::state, T1>::Mget>(
              m.v());
          return memM_interp<_tcI0, T1>(a0(x))(x);
        } else if (
            std::holds_alternative<typename memS<
                typename PrimsV<_tcI0>::mm_state::state, T1>::Mput>(m.v())) {
          const auto &[a0, a1] = std::get<
              typename memS<typename PrimsV<_tcI0>::mm_state::state, T1>::Mput>(
              m.v());
          return memM_interp<_tcI0, T1>(*a1)(PrimsV<_tcI0>::mm_state::touch(a0));
        } else {
          return std::optional<std::pair<StateV<typename _tcI0::key>, T1>>();
        }
      };
    }

    /// @p h at two types: the ticks, then a touch.
    ///
    /// @tparam _tcI0 instance of class Params
    template <Params _tcI0, typename F0>
    static stateT<StateV<typename _tcI0::key>, std::optional,
                  std::pair<uint64_t, std::monostate>> handle(F0 &&h) {
      return [=](const StateV<typename _tcI0::key> &s)
          -> std::optional<std::pair<StateV<typename _tcI0::key>, std::pair<uint64_t, std::monostate>>> {
        auto _cs =
            h(std::type_identity<uint64_t>{},
              memS<StateV<typename _tcI0::key>, uint64_t>::mget(
                  [](const StateV<typename _tcI0::key> &s0) {
                    return memS<StateV<typename _tcI0::key>, uint64_t>::mret(
                        s0.ticks);
                  }))(s);
        if (_cs.has_value()) {
          const std::pair<StateV<typename _tcI0::key>, uint64_t> &p = *_cs;
          const auto &[s_, n] = p;
          auto _cs1 = h(
              std::type_identity<std::monostate>{},
              memS<StateV<typename _tcI0::key>, std::monostate>::mget([](
                  const StateV<typename _tcI0::key> &s0) {
                return memS<StateV<typename _tcI0::key>, std::monostate>::mput(
                    s0, memS<StateV<typename _tcI0::key>, std::monostate>::mret(
                            std::monostate{}));
              }))(s_);
          if (_cs1.has_value()) {
            const std::pair<StateV<typename _tcI0::key>, std::monostate> &p0 =
                *_cs1;
            const auto &[s_p, _] = p0;
            return std::make_optional<
                std::pair<StateV<typename _tcI0::key>,
                          std::pair<uint64_t, std::monostate>>>(
                std::make_pair(s_p, std::make_pair(n, std::monostate{})));
          } else {
            return std::optional<std::pair<StateV<typename _tcI0::key>,
                                           std::pair<uint64_t,
                                                     std::monostate>>>();
          }
        } else {
          return std::optional<std::pair<StateV<typename _tcI0::key>,
                                         std::pair<uint64_t,
                                                   std::monostate>>>();
        }
      };
    }
  };

  struct Stack {
    template <typename key> using FusedS = std::pair<StateV<key>, uint64_t>;

    /// @tparam _tcI0 instance of class Params
    template <Params _tcI0, typename T1>
    static stateT<FusedS<typename _tcI0::key>, std::optional, T1>
    on_mem(std::type_identity_t<
        stateT<StateV<typename _tcI0::key>, std::optional, T1>> f) {
      return [=, f = std::move(f)](
          std::pair<StateV<typename _tcI0::key>,
                    uint64_t> pat)
          -> std::optional<std::pair<FusedS<typename _tcI0::key>, T1>> {
        auto [m, n] = std::move(pat);
        auto _cs = f(std::move(m));
        if (_cs.has_value()) {
          const std::pair<StateV<typename _tcI0::key>, T1> &p = *_cs;
          const auto &[m_, r] = p;
          return std::make_optional<
              std::pair<std::pair<StateV<typename _tcI0::key>, uint64_t>, T1>>(
              std::make_pair(std::make_pair(m_, n), r));
        } else {
          return std::optional<
              std::pair<std::pair<StateV<typename _tcI0::key>, uint64_t>,
                        T1>>();
        }
      };
    }

    /// @tparam _tcI0 instance of class Params
    template <Params _tcI0>
    static stateT<FusedS<typename _tcI0::key>, std::optional,
                  std::pair<uint64_t, std::monostate>> fused() {
      return on_mem<_tcI0, std::pair<uint64_t, std::monostate>>(
          Mem::template handle<_tcI0>([]<typename T>(std::type_identity<T>,
                                                     const auto &x0_) {
            return Mem::template memM_interp<_tcI0, T>(x0_);
          }));
    }
  };

  struct NatParams {
    using key = uint64_t;

    constexpr static uint64_t key0() { return 0; }
  };

  static_assert(Params<NatParams>);
  static inline const Stack::template FusedS<typename NatParams::key> start =
      std::make_pair(StateV<typename NatParams::key>{UINT64_C(0), UINT64_C(3)},
                     UINT64_C(7));
  static inline const uint64_t read_ticks = []() -> uint64_t {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto fused_1 =
        crane::immortal(Stack::template fused<NatParams>());
    auto _cs = fused_1(start);
    if (_cs.has_value()) {
      const std::pair<std::pair<StateV<typename NatParams::key>, uint64_t>,
                      std::pair<uint64_t, std::monostate>> &p = *_cs;
      const auto &[_, p0] = p;
      const auto &[n, _] = p0;
      return n;
    } else {
      return 0;
    }
  }();
  static inline const uint64_t touched_ticks = []() -> uint64_t {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto fused_1 =
        crane::immortal(Stack::template fused<NatParams>());
    auto _cs = fused_1(start);
    if (_cs.has_value()) {
      const std::pair<std::pair<StateV<typename NatParams::key>, uint64_t>,
                      std::pair<uint64_t, std::monostate>> &p = *_cs;
      const auto &[f, _] = p;
      const auto &[s, _] = f;
      return s.ticks;
    } else {
      return 0;
    }
  }();
};
