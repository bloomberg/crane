#include "loopify_receiver_from_temporary.h"

uint64_t LoopifyReceiverFromTemporary::go(uint64_t n) {
  return t::l().walk(n, UINT64_C(0));
}
