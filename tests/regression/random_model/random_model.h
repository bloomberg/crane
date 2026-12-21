#pragma once
/// @file
/// The model of randomness (`Monads.RandomModel`) against the C++: a program
/// using every operation on generators is run here, in the model with the
/// Mersenne Twister, and again by the extracted program, which compares. And a
/// program proved correct whatever is drawn.

#include "small_vector.h"
#include <atomic>
#include <cmath>
#include <crane_itree.h>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <persistent_array.h>
#include <random>
#include <ranges>
#include <utility>
#include <variant>

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`.
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    A a0;
  };

  struct Inr {
    B a0;
  };

  using variant_t = std::variant<Inl, Inr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum() {}

  explicit Sum(Inl _v) : v_(std::move(_v)) {}

  explicit Sum(Inr _v) : v_(std::move(_v)) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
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

struct ListDef {
  template <typename A> static A nth(uint64_t n, const List<A> &l, A default_);
};

struct RandomDefs {
  /// The greatest `int` that may be reduced modulo @p n: up to it there are
  /// equally many for each remainder. @p n is not 0.
  static int64_t last_fair(int64_t n);
  /// What is made of the number @p x drawn for one below @p n: its remainder,
  /// or another try.
  static Sum<std::monostate, int64_t> reduce(int64_t n, int64_t x);
  /// A number from 0 to `n - 1`, each as likely; 0 if @p n is 0.
  static int64_t random_below(const std::shared_ptr<std::mt19937_64> &g,
                              int64_t n);
  /// A number from @p low to @p high, both included, each as likely; @p low if
  /// @p high is less.
  static int64_t random_between(const std::shared_ptr<std::mt19937_64> &g,
                                int64_t low, int64_t high);
  /// `true` or `false`, as likely.
  static bool random_bool(const std::shared_ptr<std::mt19937_64> &g);
  /// `true` in `times` of @p out_of cases: always if `times` is @p out_of or
  /// more.
  static bool random_chance(const std::shared_ptr<std::mt19937_64> &g,
                            int64_t times0, int64_t out_of);
  /// A number from 0 to 1, 1 not included: a multiple of 2^-53, each as likely.
  static double random_float(const std::shared_ptr<std::mt19937_64> &g);
  /// One of the elements of @p a, each as likely; `None` if there are none.
  template <typename A>
  static std::optional<A> choose(const std::shared_ptr<std::mt19937_64> &g,
                                 const persistent_array<A> &a);
  /// @p a with the elements at @p i and @p j exchanged.
  template <typename A>
  static persistent_array<A> exchange(persistent_array<A> a, int64_t i,
                                      int64_t j);
  /// One step of `shuffle`, with the elements from `n` on in place: one of the
  /// `n` before goes last among them.
  template <typename A>
  static Sum<std::pair<int64_t, persistent_array<A>>, persistent_array<A>>
  shuffle_step(const std::shared_ptr<std::mt19937_64> &g,
               std::pair<int64_t, persistent_array<A>> sofar);
  /// The elements of @p a in another order, each order as likely as @p g's
  /// numbers can make it.
  template <typename A>
  static persistent_array<A> shuffle(const std::shared_ptr<std::mt19937_64> &g,
                                     const persistent_array<A> &a);
};

struct RandomModelTest {
  /// @p t, @p n times.
  template <typename A, typename F> static List<A> times(uint64_t n, F &&t) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      uint64_t n;
    };

    struct _after_times {
      A x;
    };

    using _frame = std::variant<_call, _after_times>;
    List<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{n});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [n] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (n == 0) {
          _result = List<A>::nil();
        } else {
          uint64_t n0 = n - 1;
          _stack.emplace_back(_after_times{t(std::monostate{})});
          _stack.emplace_back(_call{n0});
        }
      } else {
        auto [x] = std::move(std::get<_after_times>(_popped));
        _stack.pop_back();
        List<A> l = std::move(_result);
        _result = List<A>::cons(std::move(x), std::move(l));
      }
    }
    return _result;
  }

  /// The numbers from 0 to `n - 1`.
  static persistent_array<int64_t> fill(uint64_t n, int64_t i,
                                        persistent_array<int64_t> a);
  [[gnu::used]] static inline const persistent_array<int64_t> deck =
      fill(52, INT64_C(0), persistent_array<int64_t>(INT64_C(52), INT64_C(0)));
  static int64_t bit(bool b);
  /// Two thirds of all there are, and one: nearly a third of the numbers drawn
  /// are not accepted.
  static constexpr int64_t two_thirds = INT64_C(6148914691236517206);
  /// Some of everything, as numbers.
  static List<int64_t> sample(int64_t seed);
  [[gnu::used]] static inline const List<std::pair<int64_t,
                                                   List<int64_t>>> expectations =
      List<std::pair<int64_t, List<int64_t>>>::of({
          std::make_pair(
              INT64_C(0), List<int64_t>::of({INT64_C(1473833639386082847),
                                             INT64_C(9150924382999182533),
                                             INT64_C(364959846503117916),
                                             INT64_C(5510915564068011639),
                                             INT64_C(5001696028236419798),
                                             INT64_C(1), INT64_C(3), INT64_C(0),
                                             INT64_C(1), INT64_C(2), INT64_C(5),
                                             INT64_C(0), INT64_C(5), INT64_C(1),
                                             INT64_C(2),
                                             INT64_C(4101365204482758944),
                                             INT64_C(5143695022434509882),
                                             INT64_C(2651077910063984462),
                                             INT64_C(1344913895724074887),
                                             INT64_C(5342767887754679416),
                                             INT64_C(5207051254756331697),
                                             INT64_C(1350468791188981477),
                                             INT64_C(1385030731822695446),
                                             INT64_C(183858007790869143),
                                             INT64_C(5113507702702803725),
                                             INT64_C(3580079998021483503),
                                             INT64_C(1658305840877014492),
                                             INT64_C(1751591158197077579),
                                             INT64_C(4391879768313882565),
                                             INT64_C(2371232387645854169),
                                             INT64_C(1471524369948215519),
                                             INT64_C(1591562459371200975),
                                             INT64_C(1199315828220048388),
                                             INT64_C(2921316098480181608),
                                             INT64_C(3687539036234222399),
                                             INT64_C(1234794094773155764),
                                             INT64_C(1258132844850216231),
                                             INT64_C(4161722926731829965),
                                             INT64_C(193914280475287623),
                                             INT64_C(3236463850450465692),
                                             INT64_C(106), INT64_C(107),
                                             INT64_C(106), INT64_C(100),
                                             INT64_C(101), INT64_C(102),
                                             INT64_C(106), INT64_C(108),
                                             INT64_C(108), INT64_C(102),
                                             INT64_C(7968024747269723949),
                                             INT64_C(4883854498878481281),
                                             INT64_C(4983223599292988944),
                                             INT64_C(0), INT64_C(1), INT64_C(0),
                                             INT64_C(0), INT64_C(1), INT64_C(0),
                                             INT64_C(1), INT64_C(1), INT64_C(1),
                                             INT64_C(1), INT64_C(1), INT64_C(0),
                                             INT64_C(1), INT64_C(1), INT64_C(0),
                                             INT64_C(1), INT64_C(0), INT64_C(0),
                                             INT64_C(0), INT64_C(0),
                                             INT64_C(8137114492467195),
                                             INT64_C(5952251454410052),
                                             INT64_C(8165126091468056),
                                             INT64_C(7236250469893947),
                                             INT64_C(5412916452983995),
                                             INT64_C(37), INT64_C(36),
                                             INT64_C(41), INT64_C(10),
                                             INT64_C(31), INT64_C(50),
                                             INT64_C(46), INT64_C(49),
                                             INT64_C(36), INT64_C(0),
                                             INT64_C(16), INT64_C(32),
                                             INT64_C(20),
                                             INT64_C(7506114481220316765)})),
          std::make_pair(
              INT64_C(5489), List<int64_t>::of({INT64_C(7257142393139058515),
                                                INT64_C(2310273370083821454),
                                                INT64_C(6554785140758948860),
                                                INT64_C(8731469323574217161),
                                                INT64_C(177744139283869798),
                                                INT64_C(5), INT64_C(0),
                                                INT64_C(3), INT64_C(0),
                                                INT64_C(5), INT64_C(4),
                                                INT64_C(1), INT64_C(2),
                                                INT64_C(3), INT64_C(4),
                                                INT64_C(4609604856807462281),
                                                INT64_C(3868005752958913015),
                                                INT64_C(2298170358830506156),
                                                INT64_C(2206937293436642929),
                                                INT64_C(2952077571736910467),
                                                INT64_C(1520315926023376083),
                                                INT64_C(2264639906574086555),
                                                INT64_C(1829176248775999802),
                                                INT64_C(744393908831548720),
                                                INT64_C(4242058158131805778),
                                                INT64_C(2372821566604058249),
                                                INT64_C(5385366938463603895),
                                                INT64_C(4040759008787243273),
                                                INT64_C(2972589439756253951),
                                                INT64_C(4910569568097625048),
                                                INT64_C(2364493394331386801),
                                                INT64_C(420031072223889732),
                                                INT64_C(4657584988676359894),
                                                INT64_C(841346258078454848),
                                                INT64_C(285137837696039254),
                                                INT64_C(8732273217923493456),
                                                INT64_C(7372615333184561535),
                                                INT64_C(6765848119048555422),
                                                INT64_C(7102153868431798931),
                                                INT64_C(4556799749465694245),
                                                INT64_C(103), INT64_C(100),
                                                INT64_C(102), INT64_C(103),
                                                INT64_C(104), INT64_C(100),
                                                INT64_C(100), INT64_C(109),
                                                INT64_C(108), INT64_C(102),
                                                INT64_C(6963935716646639171),
                                                INT64_C(6584494931406821348),
                                                INT64_C(6666263815850858042),
                                                INT64_C(1), INT64_C(1),
                                                INT64_C(1), INT64_C(0),
                                                INT64_C(1), INT64_C(0),
                                                INT64_C(1), INT64_C(1),
                                                INT64_C(0), INT64_C(1),
                                                INT64_C(1), INT64_C(0),
                                                INT64_C(0), INT64_C(0),
                                                INT64_C(0), INT64_C(1),
                                                INT64_C(0), INT64_C(0),
                                                INT64_C(0), INT64_C(0),
                                                INT64_C(8843464574088582),
                                                INT64_C(6363722816089920),
                                                INT64_C(6523323503322158),
                                                INT64_C(6633306140872332),
                                                INT64_C(4678074802196782),
                                                INT64_C(29), INT64_C(5),
                                                INT64_C(26), INT64_C(0),
                                                INT64_C(46), INT64_C(4),
                                                INT64_C(46), INT64_C(8),
                                                INT64_C(36), INT64_C(35),
                                                INT64_C(43), INT64_C(29),
                                                INT64_C(34),
                                                INT64_C(6695805135623957520)})),
          std::make_pair(
              INT64_C(9223372036854775807), List<int64_t>::of({
                                                INT64_C(5052085584421716340),
                                                INT64_C(4670984577432079243),
                                                INT64_C(6357607874478734336),
                                                INT64_C(5310290449032935184),
                                                INT64_C(6678157602927296375),
                                                INT64_C(0), INT64_C(5),
                                                INT64_C(4), INT64_C(5),
                                                INT64_C(2), INT64_C(0),
                                                INT64_C(1), INT64_C(1),
                                                INT64_C(3), INT64_C(5),
                                                INT64_C(711159032341957786),
                                                INT64_C(4454206975844091619),
                                                INT64_C(3064533988586764213),
                                                INT64_C(2556140521392925279),
                                                INT64_C(1096264863186230613),
                                                INT64_C(3651511358603094961),
                                                INT64_C(718176270248652766),
                                                INT64_C(4554314122793291642),
                                                INT64_C(1727741938122898613),
                                                INT64_C(4279301294112964997),
                                                INT64_C(3591373200218964841),
                                                INT64_C(4934741953556585180),
                                                INT64_C(1790779425288340848),
                                                INT64_C(3249558319680578027),
                                                INT64_C(3707568588304177942),
                                                INT64_C(2114791464564658989),
                                                INT64_C(847912544022808696),
                                                INT64_C(2131826533306158160),
                                                INT64_C(4893885612493643986),
                                                INT64_C(3410119546449540170),
                                                INT64_C(1473833639386082847),
                                                INT64_C(9150924382999182533),
                                                INT64_C(364959846503117916),
                                                INT64_C(5510915564068011639),
                                                INT64_C(5001696028236419798),
                                                INT64_C(106), INT64_C(101),
                                                INT64_C(103), INT64_C(109),
                                                INT64_C(102), INT64_C(105),
                                                INT64_C(107), INT64_C(101),
                                                INT64_C(104), INT64_C(107),
                                                INT64_C(6169215251829983091),
                                                INT64_C(3239634605252602206),
                                                INT64_C(3362038432960814237),
                                                INT64_C(0), INT64_C(0),
                                                INT64_C(0), INT64_C(1),
                                                INT64_C(0), INT64_C(0),
                                                INT64_C(1), INT64_C(1),
                                                INT64_C(1), INT64_C(1),
                                                INT64_C(1), INT64_C(0),
                                                INT64_C(1), INT64_C(0),
                                                INT64_C(0), INT64_C(1),
                                                INT64_C(0), INT64_C(0),
                                                INT64_C(0), INT64_C(1),
                                                INT64_C(7603200311378640),
                                                INT64_C(8940350447747392),
                                                INT64_C(7088828425198542),
                                                INT64_C(7329613681137714),
                                                INT64_C(5505055541927055),
                                                INT64_C(51), INT64_C(1),
                                                INT64_C(2), INT64_C(0),
                                                INT64_C(46), INT64_C(25),
                                                INT64_C(0), INT64_C(38),
                                                INT64_C(34), INT64_C(4),
                                                INT64_C(14), INT64_C(2),
                                                INT64_C(37),
                                                INT64_C(5449877855758639210)}))});
  /// The number of the first of @p l and @p l_ to differ, if one does.
  static std::optional<uint64_t>
  first_difference(uint64_t n, const List<int64_t> &l, const List<int64_t> &l_);
  /// Run `RandomModelTest::sample` with the seed numbered @p i: `None` if it
  /// answers as the model.
  static std::optional<uint64_t> replay(uint64_t i);
  static inline const uint64_t seed_count = expectations.length();
};

struct Scripts {
  static std::optional<uint64_t> replay(uint64_t i);
  static inline const uint64_t seed_count = RandomModelTest::seed_count;
};

template <typename A> A ListDef::nth(uint64_t n, const List<A> &l, A default_) {
  const List<A> *cur_l = &l;
  while (n != 0) {
    if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
      return default_;
    }
    const auto &[_, l_] = std::get<typename List<A>::Cons>(cur_l->v());
    cur_l = l_.get();
    --n;
  }
  if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
    return default_;
  }
  const auto &[x, _] = std::get<typename List<A>::Cons>(cur_l->v());
  return x;
}

template <typename A>
std::optional<A> RandomDefs::choose(const std::shared_ptr<std::mt19937_64> &g,
                                    const persistent_array<A> &a) {
  if (a.length() == INT64_C(0)) {
    return std::optional<A>();
  }
  int64_t i = random_below(g, a.length());
  return std::make_optional<A>(a.get(i));
}

template <typename A>
persistent_array<A> RandomDefs::exchange(persistent_array<A> a, int64_t i,
                                         int64_t j) {
  A x = a.get(i);
  A y = a.get(j);
  return (std::move(a).set(i, y)).set(j, x);
}

template <typename A>
Sum<std::pair<int64_t, persistent_array<A>>, persistent_array<A>>
RandomDefs::shuffle_step(const std::shared_ptr<std::mt19937_64> &g,
                         std::pair<int64_t, persistent_array<A>> sofar) {
  auto [n, a] = std::move(sofar);
  if (n <= INT64_C(1)) {
    return Sum<std::pair<int64_t, persistent_array<A>>,
               persistent_array<A>>::inr(std::move(a));
  }
  int64_t i = random_below(g, n);
  int64_t n0 = static_cast<int64_t>((static_cast<uint64_t>(n) - 1) &
                                    UINT64_C(9223372036854775807));
  return Sum<std::pair<int64_t, persistent_array<A>>, persistent_array<A>>::inl(
      std::make_pair(n0, exchange<A>(std::move(a), i, n0)));
}

template <typename A>
persistent_array<A>
RandomDefs::shuffle(const std::shared_ptr<std::mt19937_64> &g,
                    const persistent_array<A> &a) {
  auto f = [=](std::pair<int64_t,
                         persistent_array<A>> _x0)
      -> Sum<std::pair<int64_t, persistent_array<A>>, persistent_array<A>> {
    return shuffle_step<A>(g, std::move(_x0));
  };
  return itree_iter(std::move(f), std::make_pair(a.length(), a));
}
