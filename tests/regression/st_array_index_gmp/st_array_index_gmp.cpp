#include "st_array_index_gmp.h"

mpz_class StArrayIndexGmp::reads(const mpz_class &n, const mpz_class &i) {
  return [=]() -> mpz_class {
    std::vector<mpz_class>
    a(static_cast<std::size_t>(mpz_class(n + (1_mpz)).get_ui()), (7_mpz));
    mpz_class mul1 = i * (2_mpz);
    a[mul1.get_ui()] = (n + (10_mpz));
    a[i.get_ui()] = (4_mpz);
    mpz_class x = a[mpz_class(i * (2_mpz)).get_ui()];
    mpz_class y = a[mpz_class(n >= i ? n - i : mpz_class(0)).get_ui()];
    mpz_class l = static_cast<mpz_class>(a.size());
    return ((x * (100_mpz)) + (y * (10_mpz))) + l;
  }();
}

void StArrayIndexGmp::fill(std::span<mpz_class> a, const mpz_class &k) {
  if (k <= 0) {
    return;
  }
  mpz_class k_ = k - 1;
  a[k_.get_ui()] = (k_ * k_);
  fill(a, k_);
}
