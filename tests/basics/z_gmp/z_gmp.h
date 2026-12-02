#pragma once
/// @file

#include <gmpxx.h>

struct ZGMPTest {
  static mpz_class add_test(const mpz_class &x, const mpz_class &y);
  static mpz_class mul_test(const mpz_class &x, const mpz_class &y);
  static mpz_class sub_test(const mpz_class &m, const mpz_class &n);
  static mpz_class abs_test(const mpz_class &z);
  static mpz_class opp_test(const mpz_class &x);
  static bool eqb_test(const mpz_class &x, const mpz_class &y);
  static bool ltb_test(const mpz_class &x, const mpz_class &y);
  static bool leb_test(const mpz_class &x, const mpz_class &y);
  static inline const mpz_class zero_val = (0_mpz);
  static inline const mpz_class pos_val = (42_mpz);
  static inline const mpz_class neg_val = (-7_mpz);
  static inline const mpz_class big_val = (1000_mpz);
  static mpz_class z_sign(const mpz_class &z);
};
