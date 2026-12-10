#include "deque_length_gmp.h"

mpz_class DequeLengthGmp::f(const mpz_class &n,
                            const std::deque<mpz_class> &l) {
  return n + static_cast<mpz_class>(l.size());
}
