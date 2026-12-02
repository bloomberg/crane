#include "cofix_thunk_dangling_capture.h"

CofixThunkDanglingCapture::stream
CofixThunkDanglingCapture::sconst(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> CofixThunkDanglingCapture::stream::SCons {
        return {n, sconst(n)};
      });
}

CofixThunkDanglingCapture::stream CofixThunkDanglingCapture::h(uint64_t n) {
  if (n == 0) {
    return sconst(0);
  }
  uint64_t m = n - 1;
  const List<uint64_t> &l = List<uint64_t>::cons(
      UINT64_C(1), List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil()));
  const CofixThunkDanglingCapture::stream &acc = sconst(2);
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return h(m);
    } else {
      const auto &[_, r] = std::get<List<uint64_t>::Cons>(cur_l->v());
      const List<uint64_t> &r_value = *r;
      cur_l = &r_value;
    }
  }
}

CofixThunkDanglingCapture::stream
CofixThunkDanglingCapture::g2(const CofixThunkDanglingCapture::tree &t0) {
  if (std::holds_alternative<CofixThunkDanglingCapture::tree::Leaf>(t0.v())) {
    return stream::lazy_(
        []() -> CofixThunkDanglingCapture::stream { return sconst(0); });
  } else {
    const auto &[tl, _, _] =
        std::get<CofixThunkDanglingCapture::tree::Node>(t0.v());
    const CofixThunkDanglingCapture::tree &tl_value = *tl;
    List<uint64_t> l = List<uint64_t>::nil();
    CofixThunkDanglingCapture::stream acc9 = sconst(0);
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v_mut())) {
      return stream::lazy_(
          [=,
           tl_value = tl_value]() mutable -> CofixThunkDanglingCapture::stream {
            return g2(tl_value);
          });
    } else {
      auto go12 = [=](List<std::optional<uint64_t>> l2,
                      CofixThunkDanglingCapture::stream)
          -> CofixThunkDanglingCapture::stream {
        // Tail recursion as a loop.
        List<std::optional<uint64_t>> cur_l2 = std::move(l2);
        while (true) {
          if (std::holds_alternative<List<std::optional<uint64_t>>::Nil>(
                  cur_l2.v_mut())) {
            return acc9;
          } else {
            auto &[_, r] =
                std::get<List<std::optional<uint64_t>>::Cons>(cur_l2.v_mut());
            const List<std::optional<uint64_t>> &r_value = *r;
            cur_l2 = List<std::optional<uint64_t>>(r_value);
          }
        }
      };
      return stream::lazy_([=]() mutable -> CofixThunkDanglingCapture::stream {
        return go12(List<std::optional<uint64_t>>::nil(), sconst(0));
      });
    }
  }
}

List<uint64_t>
CofixThunkDanglingCapture::stake(uint64_t k,
                                 const CofixThunkDanglingCapture::stream &s) {
  if (k == 0) {
    return List<uint64_t>::nil();
  }
  uint64_t k_ = k - 1;
  const auto &[x, r] =
      std::get<CofixThunkDanglingCapture::stream::SCons>(s.v());
  return List<uint64_t>::cons(x, stake(k_, r));
}
