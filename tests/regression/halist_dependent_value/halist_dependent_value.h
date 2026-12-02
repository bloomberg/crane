#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

struct Sumbool {
  /// Any decidability function in type `sumbool` can be turned into a function
  /// returning a boolean with the corresponding specification:
  static bool bool_of_sumbool(bool s);
};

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
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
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

  /// filter
  template <typename F0> List<A> filter(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<A>::nil();
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, l0] = std::get<typename List<A>::Cons>(_sv.v());
        if (f(x)) {
          auto _cell = typename List<A>::Cons(x, nullptr);
          List<A> &_node =
              _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
          cur = l0.get();
          continue;
        }
        cur = l0.get();
        continue;
      }
    }
    return std::move(*_root);
  }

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

/// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
/// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
template <typename A, typename P> struct SigT {
  // DATA
  A x;
  P a1;

  // ACCESSORS
  SigT<A, P> clone() const { return {x, a1}; }

  template <typename CraneU0, typename CraneU1>
  operator SigT<CraneU0, CraneU1>() const {
    return {[&]() -> CraneU0 {
              if constexpr (crane_convertible<CraneU0, const A &>) {
                return crane_convert<CraneU0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> CraneU1 {
              if constexpr (crane_convertible<CraneU1, const P &>) {
                return crane_convert<CraneU1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }

  A projT1() const {
    const auto &[a, _] = *this;
    return a;
  }
};

/// The EqDec class gives a decision procedure for a particular setoid equality.
template <typename A> using EqDec = crane::fn<bool(A, A)>;

struct EquivDec {
  template <typename A>
  static bool equiv_dec(const std::type_identity_t<EqDec<A>> &eqDec, const A &x,
                        const A &x0);
};

/// A dependent association list; halist_add keeps keys unique, and
/// halist_lookup reads the first binding.
template <typename K, typename V> using halist = List<SigT<K, V>>;

struct HAList0 {
  /// Drop every binding of @p k.
  template <typename K, typename V>
  static halist<K, V> halist_remove(const std::type_identity_t<EqDec<K>> &eq,
                                    const K &k, const List<SigT<K, V>> &m);
  /// Bind @p k to @p v at the front, replacing any old binding.
  template <typename K, typename V>
  static halist<K, V> halist_add(const std::type_identity_t<EqDec<K>> &eq,
                                 const K &k, const V &v,
                                 const List<SigT<K, V>> &m);
  /// The first binding of @p k, its value cast to `V k` along the decided key
  /// equality.
  template <typename K, typename V>
  static std::optional<V>
  halist_lookup(const std::type_identity_t<EqDec<K>> &eq, const K &k,
                const List<SigT<K, V>> &l);
};

/// `halist K V` is indexed by a value family `V : K -> Type`. Crane gives
/// `halist_add` the signature
/// `halist<T1,T2> halist_add(EqDec<T1>, T1 k, T2 v, ...)` -- the same template
/// parameter `T2` stands for the family and for the value. `T2` is deduced as
/// `vty` from the map argument, so passing a `uint64_t` for `v` leaves no
/// viable overload.
struct HalistDependentValue {
  enum class Key { KNAT, KLIST };

  template <typename P> static P key_rect(P f, P f0, Key k) {
    switch (k) {
    case Key::KNAT: {
      return f;
    }
    case Key::KLIST: {
      return f0;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P key_rec(P f, P f0, Key k) {
    return key_rect<P>(std::move(f), std::move(f0), k);
  }

  using vty = crane::obj;
  static inline const EqDec<Key> keyEq = [](Key x, Key y) -> bool {
    switch (x) {
    case Key::KNAT: {
      switch (y) {
      case Key::KNAT: {
        return true;
      }
      case Key::KLIST: {
        return false;
      }
      default:
        std::unreachable();
      }
      break;
    }
    case Key::KLIST: {
      switch (y) {
      case Key::KNAT: {
        return false;
      }
      case Key::KLIST: {
        return true;
      }
      default:
        std::unreachable();
      }
      break;
    }
    default:
      std::unreachable();
    }
  };
  static inline const halist<Key, vty> m0 = List<SigT<Key, crane::obj>>::nil();
  static inline const halist<Key, vty> m1 =
      HAList0::halist_add(keyEq, Key::KNAT, crane::obj(UINT64_C(7)), m0);
  static inline const halist<Key, vty> m2 = HAList0::halist_add(
      keyEq, Key::KLIST,
      crane::obj(List<crane::obj>::cons(
          UINT64_C(1),
          List<crane::obj>::cons(
              UINT64_C(2),
              List<crane::obj>::cons(UINT64_C(3), List<crane::obj>::nil())))),
      m1);
  static inline const uint64_t run = []() -> uint64_t {
    auto _cs = HAList0::halist_lookup(keyEq, Key::KNAT, m2);
    if (_cs.has_value()) {
      const auto &n = *_cs;
      return crane::any_cast<uint64_t>(n);
    } else {
      return 0;
    }
  }() + []() -> uint64_t {
    auto _cs1 = HAList0::halist_lookup(keyEq, Key::KLIST, m2);
    if (_cs1.has_value()) {
      const auto &l = *_cs1;
      return List<uint64_t>(crane::any_cast<List<crane::obj>>(l)).length();
    } else {
      return 0;
    }
  }();
};

template <typename A>
bool EquivDec::equiv_dec(const std::type_identity_t<EqDec<A>> &eqDec,
                         const A &x, const A &x0) {
  return eqDec(x, x0);
}

template <typename K, typename V>
halist<K, V> HAList0::halist_remove(const std::type_identity_t<EqDec<K>> &eq,
                                    const K &k, const List<SigT<K, V>> &m) {
  return m.filter([=, eq = eq, k = k](const SigT<K, V> &k_v) {
    return !Sumbool::bool_of_sumbool(
        EquivDec::equiv_dec<K>(eq, k_v.projT1(), k));
  });
}

template <typename K, typename V>
halist<K, V> HAList0::halist_add(const std::type_identity_t<EqDec<K>> &eq,
                                 const K &k, const V &v,
                                 const List<SigT<K, V>> &m) {
  return List<SigT<K, V>>::cons(SigT<K, V>::existt(k, v),
                                halist_remove<K, V>(eq, k, m));
}

template <typename K, typename V>
std::optional<V>
HAList0::halist_lookup(const std::type_identity_t<EqDec<K>> &eq, const K &k,
                       const List<SigT<K, V>> &l) {
  if (std::holds_alternative<typename List<SigT<K, V>>::Nil>(l.v())) {
    return std::optional<V>();
  } else {
    const auto &[s, l_] = std::get<typename List<SigT<K, V>>::Cons>(l.v());
    const auto &[k_, v] = s;
    if (EquivDec::equiv_dec<K>(eq, k_, k)) {
      return std::make_optional<V>(v);
    }
    return halist_lookup<K, V>(eq, k, *l_);
  }
}
