#include "comparison.h"

uint64_t Comparison::cmp_to_nat(Comparison::Cmp c) {
  switch (c) {
  case Cmp::CMPLT: {
    return 0;
  }
  case Cmp::CMPEQ: {
    return 1;
  }
  case Cmp::CMPGT: {
    return 2;
  }
  default:
    std::unreachable();
  }
}

Comparison::Cmp Comparison::compare_nats(uint64_t a, uint64_t b) {
  if (a < b) {
    return Cmp::CMPLT;
  }
  if (a == b) {
    return Cmp::CMPEQ;
  }
  return Cmp::CMPGT;
}

uint64_t Comparison::max_nat(uint64_t a, uint64_t b) {
  switch (compare_nats(a, b)) {
  case Cmp::CMPLT: {
    return b;
  }
  default: {
    return a;
  }
  }
}

uint64_t Comparison::min_nat(uint64_t a, uint64_t b) {
  switch (compare_nats(a, b)) {
  case Cmp::CMPGT: {
    return b;
  }
  default: {
    return a;
  }
  }
}

uint64_t Comparison::clamp(uint64_t val, uint64_t lo, uint64_t hi) {
  switch (compare_nats(val, lo)) {
  case Cmp::CMPLT: {
    return lo;
  }
  default: {
    switch (compare_nats(val, hi)) {
    case Cmp::CMPGT: {
      return hi;
    }
    default: {
      return val;
    }
    }
  }
  }
}

Comparison::Cmp Comparison::flip_cmp(Comparison::Cmp c) {
  switch (c) {
  case Cmp::CMPLT: {
    return Cmp::CMPGT;
  }
  case Cmp::CMPEQ: {
    return Cmp::CMPEQ;
  }
  case Cmp::CMPGT: {
    return Cmp::CMPLT;
  }
  default:
    std::unreachable();
  }
}
