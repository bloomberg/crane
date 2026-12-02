#include "type_app.h"

TypeApp::list<uint64_t> TypeApp::map_succ(const TypeApp::list<uint64_t> &l) {
  return map<uint64_t, uint64_t>([](uint64_t x) { return x + 1; }, l);
}

uint64_t TypeApp::NatMonoid::append(uint64_t n, uint64_t m) { return n + m; }
