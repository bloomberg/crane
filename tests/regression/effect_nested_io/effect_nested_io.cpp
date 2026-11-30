#include "effect_nested_io.h"

std::optional<std::string> EffectNestedIo::read_optional() {
  std::string line;
  std::getline(std::cin, line);
  return std::make_optional<std::string>(std::move(line));
}

std::pair<std::string, int64_t> EffectNestedIo::read_pair() {
  std::string line;
  std::getline(std::cin, line);
  int64_t len = static_cast<int64_t>(std::string_view{line}.size());
  return std::make_pair(std::move(line), len);
}

std::string EffectNestedIo::read_and_greet() {
  std::string name;
  std::getline(std::cin, name);
  std::string greeting = (std::string("Hello, ") + name).substr(0, 16777211);
  return greeting;
}

std::pair<std::string, std::string> EffectNestedIo::read_two_lines() {
  std::string a;
  std::getline(std::cin, a);
  std::string b;
  std::getline(std::cin, b);
  return std::make_pair(std::move(a), std::move(b));
}

std::pair<std::string, int64_t> EffectNestedIo::timed_read() {
  int64_t _x = static_cast<int64_t>(
      std::chrono::duration_cast<std::chrono::milliseconds>(
          std::chrono::steady_clock::now().time_since_epoch())
          .count());
  std::string line;
  std::getline(std::cin, line);
  int64_t t2 = static_cast<int64_t>(
      std::chrono::duration_cast<std::chrono::milliseconds>(
          std::chrono::steady_clock::now().time_since_epoch())
          .count());
  return std::make_pair(std::move(line), t2);
}

std::string EffectNestedIo::read_and_store(const std::string &key) {
  std::string line;
  std::getline(std::cin, line);
  setenv(key.c_str(), line.c_str(), 1);
  return line;
}

std::pair<std::string, std::string> EffectNestedIo::multi_read_store() {
  std::string k;
  std::getline(std::cin, k);
  setenv(std::string("KEY").c_str(), k.c_str(), 1);
  std::string v;
  std::getline(std::cin, v);
  setenv(std::string("VALUE").c_str(), v.c_str(), 1);
  return std::make_pair(std::move(k), std::move(v));
}

int64_t EffectNestedIo::read_length() {
  std::string line;
  std::getline(std::cin, line);
  return static_cast<int64_t>(std::string_view{line}.size());
}
