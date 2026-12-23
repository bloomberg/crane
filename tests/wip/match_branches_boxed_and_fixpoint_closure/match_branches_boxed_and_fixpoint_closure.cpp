#include "match_branches_boxed_and_fixpoint_closure.h"

uint64_t MatchBranchesBoxedAndFixpointClosure::f(const List<uint64_t> &q,
                                                 uint64_t v) {
  return vhd<crane::fn<uint64_t(uint64_t)>>(
      0, vec<crane::fn<uint64_t(uint64_t)>>::vcons(
             0,
             [&]() {
               if (std::holds_alternative<List<uint64_t>::Nil>(q.v())) {
                 return vhd<crane::fn<uint64_t(uint64_t)>>(
                     0, vec<crane::fn<uint64_t(uint64_t)>>::vcons(
                            0,
                            [](uint64_t y) { return y; },
                            vec<crane::fn<uint64_t(uint64_t)>>::vnil()));
               }
               auto go_impl =
                   [](auto &_self_go, List<uint64_t> l,
                      crane::fn<uint64_t(uint64_t)> a, uint64_t x) -> uint64_t {
                     if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
                       return a(x);
                     }
                     const auto &[_, r] = std::get<List<uint64_t>::Cons>(l.v());
                     const List<uint64_t> &r_value = *r;
                     return _self_go(
                         _self_go,
                         r_value,
                         [=, r_value = r_value, a = std::move(a)](uint64_t _pa0) {
                           return _self_go(_self_go, r_value, std::move(a),
                                           _pa0);
                         },
                         x);
                   };
               auto go = [=, go_impl = std::move(go_impl)](
                   List<uint64_t> l, crane::fn<uint64_t(uint64_t)> a,
                   uint64_t x) -> uint64_t {
                 return go_impl(go_impl, std::move(l), std::move(a), x);
               };
               return [=, q = q](uint64_t _pa0) {
                 return go(q, [](uint64_t y) { return y + 1; }, _pa0);
               };
             }(),
             vec<crane::fn<uint64_t(uint64_t)>>::vnil()))(v);
}
