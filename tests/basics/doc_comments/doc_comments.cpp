#include "doc_comments.h"

uint64_t DocComments::add(uint64_t n, uint64_t m) {
  if (n <= 0) {
    return m;
  }
  uint64_t p = n - 1;
  return (add(p, m) + 1);
}

uint64_t DocComments::no_doc_comment(uint64_t x) { return x; }

uint64_t DocComments::double_(uint64_t n) { return add(n, n); }
