#pragma once
/// @file
/// A reified tree with a bind, written in a definition that answers a number:
/// the bind builds the tree there as it does in `p1`, a definition answering a
/// tree. It was written as statements, for the definition is no tree's: where
/// the bound value was read the C++ did not compile, and where it was not the
/// event was lost, silently (`b` was 0). `a = 2`, `b = 2`, `c = 1`, `d = 1`,
/// `e = 5`, `g = 2`, `h = 5`.

#include <crane_itree.h>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct ItreeReifiedBindInPureFunction {
  struct logE {
    // TYPES
    struct Log {
      uint64_t a0;
    };

    struct Rd {};

    using variant_t = std::variant<Log, Rd>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    logE() {}

    explicit logE(Log _v) : v_(std::move(_v)) {}

    explicit logE(Rd _v) : v_(_v) {}

    static logE log(uint64_t a0) { return logE(Log{a0}); }

    static logE rd() { return logE(Rd{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename R>
  static uint64_t cnt(uint64_t fuel, const std::shared_ptr<ITree<R>> &t) {
    if (fuel == 0) {
      return 0;
    }
    uint64_t f = fuel - 1;
    itreeF_t<R> _cs = t->observe();
    if (std::holds_alternative<typename ITree<R>::Ret>(_cs)) {
      R _x = std::get_if<typename ITree<R>::Ret>(&_cs)->value;
      return 0;
    } else if (std::holds_alternative<typename ITree<R>::Tau>(_cs)) {
      std::shared_ptr<ITree<R>> t_ =
          std::get_if<typename ITree<R>::Tau>(&_cs)->next;
      return cnt<R>(f, t_);
    } else {
      auto e0 = crane_event_as<logE>(std::get_if<typename ITree<R>::Vis>(&_cs)
                                         ->effect);
      auto k = std::get_if<typename ITree<R>::Vis>(&_cs)->cont;
      if (std::holds_alternative<logE::Rd>(e0.v())) {
        return 1 + cnt<R>(f, k(UINT64_C(3)));
      }
      const auto &[n] = std::get<logE::Log>(e0.v());
      return 1 + n + cnt<R>(f, k(std::monostate{}));
    }
  }

  static std::shared_ptr<ITree<uint64_t>> p1();
  static inline const uint64_t a = cnt<uint64_t>(50, p1());
  static inline const uint64_t b = cnt<uint64_t>(
      50, itree_bind(itree_trigger(logE::log(UINT64_C(1))),
                     [](std::monostate) { return itree_ret(UINT64_C(7)); }));
  static inline const uint64_t c = cnt<uint64_t>(
      50, itree_bind(itree_trigger(logE::rd()),
                     [](uint64_t x) { return itree_ret(x + 1); }));
  static inline const uint64_t d = cnt<uint64_t>(
      50, itree_bind(itree_trigger(logE::rd()),
                     [](uint64_t) { return itree_ret(UINT64_C(7)); }));
  static inline const uint64_t e = cnt<uint64_t>(
      50, itree_bind(itree_trigger(logE::log(UINT64_C(1))), [](std::monostate) {
        return itree_bind(
            itree_trigger(logE::log(UINT64_C(2))),
            [](std::monostate) { return itree_ret(UINT64_C(7)); });
      }));
  static inline const uint64_t g = cnt<uint64_t>(
      50, itree_bind(itree_trigger(logE::log(UINT64_C(1))),
                     [](std::monostate) { return itree_ret(UINT64_C(7)); }));
  static inline const uint64_t h =
      cnt<uint64_t>(50, itree_bind(itree_trigger(logE::rd()), [](uint64_t x) {
        return itree_bind(itree_trigger(logE::log(x)),
                          [](std::monostate) {
                            return itree_ret(UINT64_C(7));
                          });
      }));
};
