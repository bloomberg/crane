#include "empty_match.h"

uint64_t EmptyMatch::from_empty(const EmptyMatch::empty &e) {
  return absurd<uint64_t>(e);
}
