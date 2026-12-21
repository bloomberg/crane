// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <random.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
#include <string>
#include <vector>

namespace {

int testStatus = 0;

void aSsErT(bool condition, const char *message, int line) {
  if (condition) {
    std::cout << "Error " __FILE__ "(" << line << "): " << message
              << "    (failed)" << std::endl;
    if (testStatus >= 0 && testStatus <= 100) {
      ++testStatus;
    }
  }
}

#define CHECK(X) aSsErT(!(X), #X, __LINE__)

using T = RandomTest;

persistent_array<int64_t> upto(int64_t n) {
  persistent_array<int64_t> a(n, 0);
  for (int64_t i = 0; i < n; ++i) {
    a = std::move(a).set(i, i);
  }
  return a;
}

// Whether each of the counts is near the mean: a chi-squared statistic far
// beyond what its degrees of freedom make likely.  The seeds are fixed, so
// this answers the same every time.
template <typename Counts> bool even(const Counts &counts) {
  double total = 0;
  for (auto c : counts) {
    total += c;
  }
  const double mean = total / counts.size();
  double chi = 0;
  for (auto c : counts) {
    chi += (c - mean) * (c - mean) / mean;
  }
  const double freedom = counts.size() - 1;
  return chi < freedom + 5 * std::sqrt(2 * freedom);
}

void test_seeds() {
  std::mt19937_64 engine(42);
  const auto g = T::seeded(42);
  const auto h = T::seeded(42);
  const auto copy = h;
  for (int i = 0; i < 1000; ++i) {
    const int64_t expected = static_cast<int64_t>(engine() >> 1);
    CHECK(T::any(g) == expected);
    CHECK(T::any(i % 2 ? h : copy) == expected);
  }
  CHECK(T::any(T::seeded(1)) != T::any(T::seeded(2)));
  CHECK(T::any(T::unseeded()) != T::any(T::unseeded()));
}

void test_ranges() {
  const auto g = T::seeded(7);
  std::array<int, 6> die{};
  std::array<int, 11> dice{};
  std::array<int, 3> thirds{};
  std::array<int, 2> coins{}, chances{};
  std::array<int, 10> tenths{};
  for (int i = 0; i < 60000; ++i) {
    ++die.at(T::between(g, 1, 6) - 1);
    ++dice.at(T::roll(g) - 2);
    ++coins.at(T::coin(g));
    ++chances.at(T::chance(g, 1, 4));
    const double x = T::fraction(g);
    CHECK(x >= 0 && x < 1);
    ++tenths.at(static_cast<int>(x * 10));
    // Reduced without care, the first third would come twice as often.
    const int64_t third = INT64_C(2049638230412172402);
    ++thirds.at(T::below(g, 3 * third) / third);
  }
  CHECK(even(die) && even(thirds) && even(coins) && even(tenths));
  CHECK(dice[0] > 1400 && dice[0] < 1950 && dice[5] > 9500 && dice[5] < 10500);
  CHECK(chances[1] > 14400 && chances[1] < 15600);
  CHECK(T::below(g, 0) == 0 && T::below(g, 1) == 0);
  CHECK(T::between(g, 5, 5) == 5 && T::between(g, 5, 4) == 5);
  CHECK(T::between(g, INT64_MAX, INT64_MAX) == INT64_MAX);
  CHECK(T::between(g, INT64_MAX - 1, INT64_MAX) >= INT64_MAX - 1);
  CHECK(T::between(g, 0, INT64_MAX) >= 0);
  for (int i = 0; i < 100; ++i) {
    CHECK(!T::chance(g, 0, 3) && T::chance(g, 3, 3) && T::chance(g, 4, 3));
    CHECK(T::below(g, INT64_MAX) < INT64_MAX);
  }
}

void test_arrays() {
  const auto g = T::seeded(3);
  CHECK(!T::one_of(g, upto(0)));
  CHECK(T::shuffled(g, upto(0)).length() == 0);
  CHECK(T::shuffled(g, upto(1)).get(0) == 0);
  std::array<int, 4> chosen{};
  std::array<int, 24> orders{};
  const auto four = upto(4);
  for (int i = 0; i < 24000; ++i) {
    ++chosen.at(T::one_of(g, four).value());
    const auto s = T::shuffled(g, four);
    std::array<int64_t, 4> p{s.get(0), s.get(1), s.get(2), s.get(3)};
    int order = 0;
    while (std::prev_permutation(p.begin(), p.end())) {
      ++order;
    }
    ++orders.at(order);
  }
  CHECK(even(chosen) && even(orders));
  // The array given stays as it was.
  CHECK(four.get(0) == 0 && four.get(3) == 3);
  // A big one, in one pass.
  const int64_t n = 300000;
  const auto big = T::shuffled(g, upto(n));
  std::vector<bool> seen(n);
  int64_t still = 0;
  for (int64_t i = 0; i < n; ++i) {
    seen.at(big.get(i)) = true;
    still += big.get(i) == i;
  }
  CHECK(std::find(seen.begin(), seen.end(), false) == seen.end() && still < 20);
}

void test_system() {
  std::set<int64_t> numbers;
  std::array<int, 6> die{};
  for (int i = 0; i < 6000; ++i) {
    const int64_t x = T::secret();
    CHECK(x >= 0);
    numbers.insert(x);
    ++die.at(T::secret_below(6));
  }
  CHECK(numbers.size() == 6000);
  // Not repeatable: only what cannot fail by chance.
  CHECK(*std::min_element(die.begin(), die.end()) > 600);
  CHECK(T::token(0).empty() && T::token(16).size() == 16);
  CHECK(T::token(16) != T::token(16));
  const std::string bytes = T::token(100000);
  CHECK(std::set<char>(bytes.begin(), bytes.end()).size() == 256);
}

} // namespace

int main() {
  test_seeds();
  test_ranges();
  test_arrays();
  test_system();
  std::cout << (testStatus ? "FAIL" : "PASS") << ": random\n";
  return testStatus;
}
