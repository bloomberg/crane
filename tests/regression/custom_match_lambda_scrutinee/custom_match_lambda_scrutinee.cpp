#include "custom_match_lambda_scrutinee.h"

bool CustomMatchLambdaScrutinee::dtyp_base_eq_dec(
    const CustomMatchLambdaScrutinee::dtyp_base &t1,
    const CustomMatchLambdaScrutinee::dtyp_base &t2) {
  if (std::holds_alternative<CustomMatchLambdaScrutinee::dtyp_base::DTYPE_I>(
          t1.v())) {
    const auto &[sz] =
        std::get<CustomMatchLambdaScrutinee::dtyp_base::DTYPE_I>(t1.v());
    if (std::holds_alternative<CustomMatchLambdaScrutinee::dtyp_base::DTYPE_I>(
            t2.v())) {
      const auto &[sz0] =
          std::get<CustomMatchLambdaScrutinee::dtyp_base::DTYPE_I>(t2.v());

      if ([&]() {
        auto f_impl =
            [](auto &_self_f, const Positive &p, const Positive &x) -> bool {
              if (std::holds_alternative<Positive::XI>(p.v())) {
                const auto &[p0] = std::get<Positive::XI>(p.v());
                if (std::holds_alternative<Positive::XI>(x.v())) {
                  const auto &[p1] = std::get<Positive::XI>(x.v());
                  if (_self_f(_self_f, *p0, *p1)) {
                    return true;
                  }
                  return false;
                } else {
                  return false;
                }
              } else if (std::holds_alternative<Positive::XO>(p.v())) {
                const auto &[p0] = std::get<Positive::XO>(p.v());
                if (std::holds_alternative<Positive::XO>(x.v())) {
                  const auto &[p1] = std::get<Positive::XO>(x.v());
                  if (_self_f(_self_f, *p0, *p1)) {
                    return true;
                  }
                  return false;
                } else {
                  return false;
                }
              } else {
                if (std::holds_alternative<Positive::XH>(x.v())) {
                  return true;
                } else {
                  return false;
                }
              }
            };
        auto f = [&](const Positive &p, const Positive &x) -> bool {
          return f_impl(f_impl, p, x);
        };
        return f(sz, sz0);
      }()) {
        return true;
      }

      return false;
    } else {
      return false;
    }
  } else if (
      std::holds_alternative<CustomMatchLambdaScrutinee::dtyp_base::DTYPE_Iptr>(
          t1.v())) {
    if (std::holds_alternative<
            CustomMatchLambdaScrutinee::dtyp_base::DTYPE_Iptr>(t2.v())) {
      return true;
    } else {
      return false;
    }
  } else if (
      std::holds_alternative<CustomMatchLambdaScrutinee::dtyp_base::DTYPE_FP>(
          t1.v())) {
    const auto &[fp] =
        std::get<CustomMatchLambdaScrutinee::dtyp_base::DTYPE_FP>(t1.v());
    if (std::holds_alternative<CustomMatchLambdaScrutinee::dtyp_base::DTYPE_FP>(
            t2.v())) {
      const auto &[fp0] =
          std::get<CustomMatchLambdaScrutinee::dtyp_base::DTYPE_FP>(t2.v());
      switch (fp) {
      case Fpv::FP_HALF: {
        switch (fp0) {
        case Fpv::FP_HALF: {
          return true;
        }
        default: {
          return false;
        }
        }
        break;
      }
      case Fpv::FP_FLOAT: {
        switch (fp0) {
        case Fpv::FP_FLOAT: {
          return true;
        }
        default: {
          return false;
        }
        }
        break;
      }
      case Fpv::FP_DOUBLE: {
        switch (fp0) {
        case Fpv::FP_DOUBLE: {
          return true;
        }
        default: {
          return false;
        }
        }
        break;
      }
      default:
        std::unreachable();
      }
    } else {
      return false;
    }
  } else {
    const auto &[sz] =
        std::get<CustomMatchLambdaScrutinee::dtyp_base::DTYPE_B>(t1.v());
    if (std::holds_alternative<CustomMatchLambdaScrutinee::dtyp_base::DTYPE_B>(
            t2.v())) {
      const auto &[sz0] =
          std::get<CustomMatchLambdaScrutinee::dtyp_base::DTYPE_B>(t2.v());

      if ([&]() {
        auto f_impl =
            [](auto &_self_f, const Positive &p, const Positive &x) -> bool {
              if (std::holds_alternative<Positive::XI>(p.v())) {
                const auto &[p0] = std::get<Positive::XI>(p.v());
                if (std::holds_alternative<Positive::XI>(x.v())) {
                  const auto &[p1] = std::get<Positive::XI>(x.v());
                  if (_self_f(_self_f, *p0, *p1)) {
                    return true;
                  }
                  return false;
                } else {
                  return false;
                }
              } else if (std::holds_alternative<Positive::XO>(p.v())) {
                const auto &[p0] = std::get<Positive::XO>(p.v());
                if (std::holds_alternative<Positive::XO>(x.v())) {
                  const auto &[p1] = std::get<Positive::XO>(x.v());
                  if (_self_f(_self_f, *p0, *p1)) {
                    return true;
                  }
                  return false;
                } else {
                  return false;
                }
              } else {
                if (std::holds_alternative<Positive::XH>(x.v())) {
                  return true;
                } else {
                  return false;
                }
              }
            };
        auto f = [&](const Positive &p, const Positive &x) -> bool {
          return f_impl(f_impl, p, x);
        };
        return f(sz, sz0);
      }()) {
        return true;
      }

      return false;
    } else {
      return false;
    }
  }
}

bool CustomMatchLambdaScrutinee::dtyp_base_eqb(
    const CustomMatchLambdaScrutinee::dtyp_base &a,
    const CustomMatchLambdaScrutinee::dtyp_base &b) {
  if (dtyp_base_eq_dec(a, b)) {
    return true;
  }
  return false;
}
