#include "cofix_thunk_dangling_capture.h"

CofixThunkDanglingCapture::stream
CofixThunkDanglingCapture::sconst(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> typename CofixThunkDanglingCapture::stream::SCons {
        return {n, sconst(n)};
      });
}

CofixThunkDanglingCapture::stream CofixThunkDanglingCapture::h(uint64_t n) {
  if (n <= 0) {
    return stream::lazy_([]() -> CofixThunkDanglingCapture::stream {
      return sconst(UINT64_C(0));
    });
  }
  uint64_t m = n - 1;
  auto go = [=](List<uint64_t> l,
                CofixThunkDanglingCapture::stream)
      -> CofixThunkDanglingCapture::stream {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    List<uint64_t> _loop_l = std::move(l);
    while (true) {
      if (std::holds_alternative<typename List<uint64_t>::Nil>(_loop_l.v_mut())) {
        return h(m);
      } else {
        auto &[_, a1] =
            std::get<typename List<uint64_t>::Cons>(_loop_l.v_mut());
        const List<uint64_t> &a1_value = *a1;
        _loop_l = List<uint64_t>(a1_value);
      }
    }
  };
  return stream::lazy_([=]() mutable -> CofixThunkDanglingCapture::stream {
    return go(List<uint64_t>::cons(
        UINT64_C(1), List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())),
              [&]() -> CofixThunkDanglingCapture::stream {
                if (n <= 0) {
                  return h(m);
                }
                return sconst(UINT64_C(2));
              }());
  });
}

CofixThunkDanglingCapture::stream
CofixThunkDanglingCapture::g2(const CofixThunkDanglingCapture::tree &t0) {
  if (std::holds_alternative<typename CofixThunkDanglingCapture::tree::Leaf>(
          t0.v())) {
    return stream::lazy_([]() -> CofixThunkDanglingCapture::stream {
      return sconst(UINT64_C(0));
    });
  } else {
    const auto &[a0, _, _] =
        std::get<typename CofixThunkDanglingCapture::tree::Node>(t0.v());
    const CofixThunkDanglingCapture::tree &a0_value = *a0;
    List<uint64_t> l = List<uint64_t>::nil();
    CofixThunkDanglingCapture::stream acc9 = sconst(UINT64_C(0));
    if (std::holds_alternative<typename List<uint64_t>::Nil>(l.v_mut())) {
      return stream::lazy_(
          [=,
           a0_value = a0_value]() mutable -> CofixThunkDanglingCapture::stream {
            return g2(a0_value);
          });
    } else {
      auto go12 = [=](List<std::optional<uint64_t>> l2,
                      CofixThunkDanglingCapture::stream)
          -> CofixThunkDanglingCapture::stream {
        // Loop replaces the tail recursion: each recursive call updates the
        // loop variables.
        List<std::optional<uint64_t>> _loop_l2 = std::move(l2);
        while (true) {
          if (std::holds_alternative<
                  typename List<std::optional<uint64_t>>::Nil>(_loop_l2.v_mut())) {
            return acc9;
          } else {
            auto &[_, a11] =
                std::get<typename List<std::optional<uint64_t>>::Cons>(
                    _loop_l2.v_mut());
            const List<std::optional<uint64_t>> &a11_value = *a11;
            _loop_l2 = List<std::optional<uint64_t>>(a11_value);
          }
        }
      };
      return stream::lazy_([=]() mutable -> CofixThunkDanglingCapture::stream {
        return go12(List<std::optional<uint64_t>>::nil(), sconst(UINT64_C(0)));
      });
    }
  }
}

List<uint64_t>
CofixThunkDanglingCapture::stake(uint64_t k,
                                 const CofixThunkDanglingCapture::stream &s) {
  if (k <= 0) {
    return List<uint64_t>::nil();
  }
  uint64_t k_ = k - 1;
  const auto &[a0, a1] =
      std::get<typename CofixThunkDanglingCapture::stream::SCons>(s.v());
  return List<uint64_t>::cons(a0, stake(k_, a1));
}
