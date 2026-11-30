#pragma once
/// @file
/// A natural transformation stored in a record field of quantified type,
/// `mkNt (fun X => nt6 X)`, read back with `run_nt r` and passed where the
/// quantifier is expected.  Expected: 2 and 9.  Actual: the C++ does not
/// compile: the box built for the field calls `nt6` at a type it is not
/// declared at ("no matching function for call to 'nt6'", "no viable
/// conversion from lambda to crane::fn\<crane::obj(crane::obj)\>"), and
/// for `nt5`, made a method of `two`, "no member named 'nt5' in
/// 'crane::obj'".  Fails on main 365a475ea too.  Found by Ephyra round 32
/// (FZ_RANK2).

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

template <typename A> struct List;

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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
          }
        }()) {}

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
    const List<A> *_self = this;

    // Explicit stack replaces the non-tail recursion of length: _call frames
    // are pending calls, _after frames resume a caller.
    struct _call {
      const List<A> *_self;
    };

    struct _after_length_in_Cons {};

    using _frame = std::variant<_call, _after_length_in_Cons>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<A> *_self = _f._self;
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = 0;
        } else {
          const auto &[_, a1] = std::get<typename List<A>::Cons>(_sv.v());
          _stack.emplace_back(_after_length_in_Cons{});
          _stack.emplace_back(_call{crane_raw(a1)});
        }
      } else {
        auto _f = std::move(std::get<_after_length_in_Cons>(_popped));
        _stack.pop_back();
        _result = (_result + 1);
      }
    }
    return _result;
  }
};

struct RecordRank2FieldPolyCtor {
  template <typename A> struct box {
    // DATA
    A a0;

    // ACCESSORS
    box<A> clone() const { return {a0}; }

    template <typename CraneU> operator box<CraneU>() const {
      return {[&]() -> CraneU {
        if constexpr (crane_convertible<CraneU, const A &>) {
          return crane_convert<CraneU>(a0);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }

    // CREATORS
    static box<A> box0(A a0) { return {std::move(a0)}; }

    List<A> nt6() const {
      const auto &[a0] = *this;
      return List<A>::cons(a0, List<A>::nil());
    }

    template <typename T1, typename F0> T1 box_rec(F0 &&f) const {
      return this->template box_rect<T1>(f);
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, const A &>
    T1 box_rect(F0 &&f) const {
      const auto &[a0] = *this;
      return f(a0);
    }
  };

  template <typename A> struct two {
    // DATA
    A a0;
    A a1;

    // ACCESSORS
    two<A> clone() const { return {a0, a1}; }

    template <typename CraneU> operator two<CraneU>() const {
      return {[&]() -> CraneU {
                if constexpr (crane_convertible<CraneU, const A &>) {
                  return crane_convert<CraneU>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }(),
              [&]() -> CraneU {
                if constexpr (crane_convertible<CraneU, const A &>) {
                  return crane_convert<CraneU>(a1);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
    }

    // CREATORS
    static two<A> two0(A a0, A a1) { return {std::move(a0), std::move(a1)}; }

    box<A> nt5() const {
      const auto &[_, a1] = *this;
      return box<A>::box0(a1);
    }

    template <typename T1, typename F0> T1 two_rec(F0 &&f) const {
      return this->template two_rect<T1>(f);
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, const A &, const A &>
    T1 two_rect(F0 &&f) const {
      const auto &[a1, a2] = *this;
      return f(a1, a2);
    }
  };

  template <typename F, typename G> struct ntbox {
    crane::fn<G(F)> run_nt;

    // ACCESSORS
    template <typename CraneU0, typename CraneU1>
    operator ntbox<CraneU0, CraneU1>() const {
      return {crane_convert<crane::fn<CraneU1(CraneU0)>>(run_nt)};
    }
  };

  template <typename T1, typename T2, typename T3>
  static crane::rebind_t<T2, T3> run_nt(const ntbox<T1, T2> &n,
                                        crane::rebind_t<T1, T3> x) {
    return crane_container_cast<crane::rebind_t<T2, T3>>(
        n.run_nt(crane_container_cast<T1>(std::move(x))));
  }

  template <typename F0> static uint64_t use6(F0 &&h) {
    return h(box<uint64_t>::box0(UINT64_C(4))).length() +
           h(box<bool>::box0(true)).length();
  }

  static inline const uint64_t t_1 = []() {
    return []() {
      auto r = ntbox<crane::obj, crane::obj>{
          [](const box<crane::obj> &_x) { return _x.nt6(); }};
      return use6([=, r = std::move(r)]<typename X>(const box<X> &x0_)
                      -> List<X> {
        return run_nt<box<crane::obj>, List<crane::obj>, X>(r, x0_);
      });
    }();
  }();

  template <typename F0> static uint64_t use5(F0 &&h) {
    const auto &_sv = h(two<uint64_t>::two0(UINT64_C(3), UINT64_C(9)));
    const auto &[a0] = _sv;
    return a0;
  }

  static inline const uint64_t t_2 = []() {
    return []() {
      auto r = ntbox<crane::obj, crane::obj>{
          [](const auto &_x) { return _x.nt5(); }};
      return use5([=, r = std::move(r)]<typename X>(const two<X> &x0_)
                      -> box<X> {
        return run_nt<two<crane::obj>, box<crane::obj>, X>(r, x0_);
      });
    }();
  }();
};
