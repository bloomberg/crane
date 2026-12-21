#include "random.h"

std::shared_ptr<std::mt19937_64> RandomTest::seeded(int64_t seed) {
  return std::make_shared<std::mt19937_64>(static_cast<uint64_t>(seed));
}

std::shared_ptr<std::mt19937_64> RandomTest::unseeded() {
  return Random::system_generator();
}

int64_t RandomTest::any(const std::shared_ptr<std::mt19937_64> &g) {
  return static_cast<int64_t>((*g)() >> 1);
}

int64_t RandomTest::below(const std::shared_ptr<std::mt19937_64> &g,
                          int64_t n) {
  return Random::random_below(g, n);
}

int64_t RandomTest::between(const std::shared_ptr<std::mt19937_64> &g,
                            int64_t low, int64_t high) {
  return Random::random_between(g, low, high);
}

bool RandomTest::coin(const std::shared_ptr<std::mt19937_64> &g) {
  return Random::random_bool(g);
}

bool RandomTest::chance(const std::shared_ptr<std::mt19937_64> &g,
                        int64_t times, int64_t out_of) {
  return Random::random_chance(g, times, out_of);
}

double RandomTest::fraction(const std::shared_ptr<std::mt19937_64> &g) {
  return Random::random_float(g);
}

std::optional<int64_t>
RandomTest::one_of(const std::shared_ptr<std::mt19937_64> &g,
                   const persistent_array<int64_t> &a) {
  return Random::choose<int64_t>(g, a);
}

persistent_array<int64_t>
RandomTest::shuffled(const std::shared_ptr<std::mt19937_64> &g,
                     const persistent_array<int64_t> &a) {
  return Random::shuffle<int64_t>(g, a);
}

int64_t RandomTest::secret() {
  std::random_device device;
  auto high = static_cast<uint64_t>(device());
  return static_cast<int64_t>(
      ((high << 32) | static_cast<uint64_t>(device())) >> 1);
}

int64_t RandomTest::secret_below(int64_t n) { return Random::system_below(n); }

std::string RandomTest::token(int64_t n) {
  std::random_device device;
  std::string
  bytes(static_cast<std::size_t>(std::min<int64_t>(n, INT64_C(16777211))),
        '\0');
  std::generate(bytes.begin(), bytes.end(), std::ref(device));
  return bytes;
}

int64_t RandomTest::roll(const std::shared_ptr<std::mt19937_64> &g) {
  int64_t a = Random::random_between(g, INT64_C(1), INT64_C(6));
  int64_t b = Random::random_between(g, INT64_C(1), INT64_C(6));
  return static_cast<int64_t>(
      (static_cast<uint64_t>(a) + static_cast<uint64_t>(b)) &
      UINT64_C(9223372036854775807));
}

std::shared_ptr<std::mt19937_64> Random::system_generator() {
  std::random_device device;
  auto high = static_cast<uint64_t>(device());
  int64_t seed = static_cast<int64_t>(
      ((high << 32) | static_cast<uint64_t>(device())) >> 1);
  return std::make_shared<std::mt19937_64>(static_cast<uint64_t>(seed));
}

int64_t Random::last_fair(int64_t n) {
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

Sum<std::monostate, int64_t> Random::reduce(int64_t n, int64_t x) {
  if (x <= last_fair(n)) {
    return Sum<std::monostate, int64_t>::inr(n == 0 ? x : x % (n | (n == 0)));
  }
  return Sum<std::monostate, int64_t>::inl(std::monostate{});
}

int64_t Random::random_below(const std::shared_ptr<std::mt19937_64> &g,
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

int64_t Random::system_below(int64_t n) {
  if (n == INT64_C(0)) {
    return INT64_C(0);
  }
  auto f = [=](std::monostate) {
    std::random_device device;
    auto high = static_cast<uint64_t>(device());
    int64_t x = static_cast<int64_t>(
        ((high << 32) | static_cast<uint64_t>(device())) >> 1);
    return reduce(n, x);
  };
  auto tt1 = std::monostate{};
  return itree_iter(std::move(f), std::move(tt1));
}

int64_t Random::random_between(const std::shared_ptr<std::mt19937_64> &g,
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

bool Random::random_bool(const std::shared_ptr<std::mt19937_64> &g) {
  int64_t x = static_cast<int64_t>((*g)() >> 1);
  return x < INT64_C(4611686018427387904);
}

bool Random::random_chance(const std::shared_ptr<std::mt19937_64> &g,
                           int64_t times, int64_t out_of) {
  if (out_of <= times) {
    return true;
  }
  int64_t x = random_below(g, out_of);
  return x < times;
}

double Random::random_float(const std::shared_ptr<std::mt19937_64> &g) {
  int64_t x = static_cast<int64_t>((*g)() >> 1);
  return double(static_cast<int64_t>(static_cast<uint64_t>(x) >> 10)) * 0x1p-53;
}
