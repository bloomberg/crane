#include "record_closure_escape.h"

uint64_t RecordClosureEscape::sum_values(const RecordClosureEscape::tree &t,
                                         uint64_t x) {
  if (std::holds_alternative<RecordClosureEscape::tree::Leaf>(t.v())) {
    return x;
  }
  const auto &[l, v, r] = std::get<RecordClosureEscape::tree::Node>(t.v());
  if (std::holds_alternative<RecordClosureEscape::tree::Leaf>(l->v())) {
    return v + x;
  }
  const auto &[_, lv, _] = std::get<RecordClosureEscape::tree::Node>(l->v());
  if (std::holds_alternative<RecordClosureEscape::tree::Leaf>(r->v())) {
    return lv + x;
  }
  const auto &[_, rv, _] = std::get<RecordClosureEscape::tree::Node>(r->v());
  return lv + rv + v + x;
}

RecordClosureEscape::fn_record
RecordClosureEscape::record_escape(RecordClosureEscape::tree t) {
  return fn_record{
      [=, t = std::move(t)](uint64_t _x0) -> uint64_t {
        return sum_values(t, _x0);
      },
      42};
}

uint64_t
RecordClosureEscape::use_record(const RecordClosureEscape::fn_record &r) {
  return r.fn_field(r.val_field);
}
