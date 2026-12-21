#include "random_model.h"

persistent_array<int64_t> RandomModelTest::fill(uint64_t n, int64_t i,
                                                persistent_array<int64_t> a) {
  persistent_array<int64_t> cur_a = std::move(a);
  while (n != 0) {
    int64_t _next_i = static_cast<int64_t>((static_cast<uint64_t>(i) + 1) &
                                           UINT64_C(9223372036854775807));
    cur_a = std::move(cur_a).set(i, i);
    --n;
    i = _next_i;
  }
  return cur_a;
}

int64_t RandomModelTest::bit(bool b) {
  if (b) {
    return INT64_C(1);
  }
  return INT64_C(0);
}

List<int64_t> RandomModelTest::sample(int64_t seed) {
  std::shared_ptr<std::mt19937_64> g =
      std::make_shared<std::mt19937_64>(static_cast<uint64_t>(seed));
  std::shared_ptr<std::mt19937_64> other = std::make_shared<std::mt19937_64>(
      static_cast<uint64_t>(static_cast<int64_t>(
          (static_cast<uint64_t>(seed) + 1) & UINT64_C(9223372036854775807))));
  List<int64_t> a = times<int64_t>(
      5, [=](std::monostate) { return static_cast<int64_t>((*g)() >> 1); });
  List<int64_t> b = times<int64_t>(10, [=](std::monostate) {
    return RandomDefs::random_below(g, INT64_C(6));
  });
  List<int64_t> c = times<int64_t>(20, [=](std::monostate) {
    return RandomDefs::random_below(g, two_thirds);
  });
  List<int64_t> d =
      times<int64_t>(5, [=, other = std::move(other)](std::monostate) {
        return static_cast<int64_t>((*other)() >> 1);
      });
  List<int64_t> e = times<int64_t>(10, [=](std::monostate) {
    return RandomDefs::random_between(g, INT64_C(100), INT64_C(109));
  });
  List<int64_t> f = times<int64_t>(3, [=](std::monostate) {
    return RandomDefs::random_between(g, INT64_C(0),
                                      INT64_C(9223372036854775807));
  });
  List<int64_t> h = times<int64_t>(10, [=](std::monostate) {
    bool x = RandomDefs::random_bool(g);
    return bit(x);
  });
  List<int64_t> i = times<int64_t>(10, [=](std::monostate) {
    bool x = RandomDefs::random_chance(g, INT64_C(1), INT64_C(3));
    return bit(x);
  });
  List<int64_t> j = times<int64_t>(5, [=](std::monostate) {
    double x = RandomDefs::random_float(g);
    auto fst1 =
        (
            std::isfinite(x) && x != 0.0 ? std::pair<double, int64_t>(
                                               std::scalbn(x,
                                                           -(std::ilogb(x) +
                                                             1)),
                                               static_cast<int64_t>(
                                                   std::ilogb(x)) +
                                               2102)
                                         : std::pair<double, int64_t>(x,
                                                                      0))
            .first;
    return std::fabs(fst1) >= (0.5) && std::fabs(fst1) < (1.0) ? static_cast<
                                                                     int64_t>(std::ldexp(std::fabs(fst1), 53))
                                                               : 0;
  });
  List<int64_t> k = times<int64_t>(5, [=](std::monostate) -> int64_t {
    std::optional<int64_t> x = RandomDefs::choose<int64_t>(g, deck);
    if (x.has_value()) {
      const int64_t &x0 = *x;
      return x0;
    }
    return INT64_C(1000);
  });
  persistent_array<int64_t> l = RandomDefs::shuffle<int64_t>(g, deck);
  persistent_array<int64_t> m = RandomDefs::shuffle<int64_t>(g, l);
  int64_t n = static_cast<int64_t>((*g)() >> 1);
  return a.app(b.app(c.app(d.app(e.app(f.app(h.app(i.app(j.app(k.app(List<int64_t>::cons(l.get(INT64_C(0)), List<int64_t>::cons(l.get(INT64_C(1)), List<int64_t>::cons(l.get(INT64_C(25)), List<int64_t>::cons(l.get(INT64_C(51)), List<int64_t>::cons(m.get(INT64_C(0)), List<int64_t>::cons(m.get(INT64_C(1)), List<int64_t>::cons(m.get(INT64_C(25)), List<int64_t>::cons(m.get(INT64_C(51)), List<int64_t>::cons(n, List<int64_t>::nil())))))))))))))))))));
}

std::optional<uint64_t>
RandomModelTest::first_difference(uint64_t n, const List<int64_t> &l,
                                  const List<int64_t> &l_) {
  const List<int64_t> *cur_l_ = &l_;
  const List<int64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<int64_t>::Cons>(&cur_l->v())) {
    const auto &[x, l0] = *c;
    if (std::holds_alternative<List<int64_t>::Nil>(cur_l_->v())) {
      return std::make_optional<uint64_t>(n);
    }
    const auto &[x_, l_0] = std::get<List<int64_t>::Cons>(cur_l_->v());
    if (x == x_) {
      cur_l_ = l_0.get();
      cur_l = l0.get();
      ++n;
    } else {
      return std::make_optional<uint64_t>(n);
    }
  }
  if (std::holds_alternative<List<int64_t>::Nil>(cur_l_->v())) {
    return std::optional<uint64_t>();
  }
  return std::make_optional<uint64_t>(n);
}

std::optional<uint64_t> RandomModelTest::replay(uint64_t i) {
  auto [seed, l] = ListDef::nth<std::pair<int64_t, List<int64_t>>>(
      i, expectations, std::make_pair(INT64_C(0), List<int64_t>::nil()));
  return first_difference(0, l, sample(seed));
}

std::optional<uint64_t> Scripts::replay(uint64_t i) {
  return RandomModelTest::replay(i);
}

int64_t RandomDefs::last_fair(int64_t n) {
  int64_t add1 = static_cast<int64_t>(
      (static_cast<uint64_t>(
           n == 0 ? INT64_C(9223372036854775807)
                  : INT64_C(9223372036854775807) % (n | (n == 0))) +
       1) &
      UINT64_C(9223372036854775807));
  return static_cast<int64_t>(
      (UINT64_C(9223372036854775807) -
       static_cast<uint64_t>(n == 0 ? add1 : add1 % (n | (n == 0)))) &
      UINT64_C(9223372036854775807));
}

Sum<std::monostate, int64_t> RandomDefs::reduce(int64_t n, int64_t x) {
  if (x <= last_fair(n)) {
    return Sum<std::monostate, int64_t>::inr(n == 0 ? x : x % (n | (n == 0)));
  }
  return Sum<std::monostate, int64_t>::inl(std::monostate{});
}

int64_t RandomDefs::random_below(const std::shared_ptr<std::mt19937_64> &g,
                                 int64_t n) {
  if (n == INT64_C(0)) {
    return INT64_C(0);
  }
  auto f = [=](std::monostate) {
    int64_t x = static_cast<int64_t>((*g)() >> 1);
    return reduce(n, x);
  };
  auto tt1 = std::monostate{};
  return itree_iter(std::move(f), std::move(tt1));
}

int64_t RandomDefs::random_between(const std::shared_ptr<std::mt19937_64> &g,
                                   int64_t low, int64_t high) {
  if (high <= low) {
    return low;
  }
  int64_t more =
      static_cast<int64_t>(
          (static_cast<uint64_t>(static_cast<int64_t>(
               (static_cast<uint64_t>(high) - static_cast<uint64_t>(low)) &
               UINT64_C(9223372036854775807))) +
           1) &
          UINT64_C(9223372036854775807));
  if (more == INT64_C(0)) {
    return static_cast<int64_t>((*g)() >> 1);
  }
  int64_t x = random_below(g, more);
  return static_cast<int64_t>(
      (static_cast<uint64_t>(low) + static_cast<uint64_t>(x)) &
      UINT64_C(9223372036854775807));
}

bool RandomDefs::random_bool(const std::shared_ptr<std::mt19937_64> &g) {
  int64_t x = static_cast<int64_t>((*g)() >> 1);
  return x < INT64_C(4611686018427387904);
}

bool RandomDefs::random_chance(const std::shared_ptr<std::mt19937_64> &g,
                               int64_t times0, int64_t out_of) {
  if (out_of <= times0) {
    return true;
  }
  int64_t x = random_below(g, out_of);
  return x < times0;
}

double RandomDefs::random_float(const std::shared_ptr<std::mt19937_64> &g) {
  int64_t x = static_cast<int64_t>((*g)() >> 1);
  return double(static_cast<int64_t>(static_cast<uint64_t>(x) >> 10)) * 0x1p-53;
}
