#include "list_literal_factory.h"

ListLiteralFactory::seq
ListLiteralFactory::rseq_to_seq(const ListLiteralFactory::rseq &r,
                                ListLiteralFactory::seq acc) {
  if (std::holds_alternative<ListLiteralFactory::rseq::Start>(r.v())) {
    return acc;
  }
  const auto &[r_, n] = std::get<ListLiteralFactory::rseq::Then>(r.v());
  return rseq_to_seq(*r_, seq::more(n, std::move(acc)));
}

ListLiteralFactory::seq ListLiteralFactory::with_var(uint64_t x) {
  return seq::more(x, seq::more(2, seq::more(3, seq::done())));
}

uint64_t ListLiteralFactory::var_sum(uint64_t x) {
  return with_var(x).seq_sum();
}
