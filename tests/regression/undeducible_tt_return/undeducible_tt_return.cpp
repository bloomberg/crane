#include "undeducible_tt_return.h"

std::optional<Nat> UndeducibleTtReturn::use(
    const Sum1<ReqA<crane::obj>, ReqB<crane::obj>, Nat> &ab) {
  return Handler::template case_<ReqA<crane::obj>, ReqB<crane::obj>, Nat>(
      []<typename X>(std::type_identity<X>,
                     const ReqA<X> &e) -> std::optional<X> {
        const auto &[x0] = e;
        return std::make_optional<X>(x0);
      },
      []<typename X>(std::type_identity<X>,
                     const ReqB<X> &b) -> std::optional<X> {
        const auto &[x0] = b;
        return std::make_optional<X>(x0);
      },
      ab);
}
