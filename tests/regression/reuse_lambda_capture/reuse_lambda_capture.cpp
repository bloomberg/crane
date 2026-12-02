#include "reuse_lambda_capture.h"

uint64_t ReuseLambdaCapture::length(const ReuseLambdaCapture::mylist &l) {
  if (std::holds_alternative<ReuseLambdaCapture::mylist::Mycons>(l.v())) {
    const auto &[_, t] = std::get<ReuseLambdaCapture::mylist::Mycons>(l.v());
    return 1 + length(*t);
  } else {
    return 0;
  }
}

ReuseLambdaCapture::mylist
ReuseLambdaCapture::add_length_to_each(const ReuseLambdaCapture::mylist &l,
                                       bool b) {
  if (b) {
    if (std::holds_alternative<ReuseLambdaCapture::mylist::Mycons>(l.v())) {
      const auto &[h, t] = std::get<ReuseLambdaCapture::mylist::Mycons>(l.v());
      const ReuseLambdaCapture::mylist &t_value = *t;
      return mylist::mycons(
          h + 1,
          map([=, l = l](uint64_t x) { return x + length(l); }, t_value));
    } else {
      return mylist::mynil();
    }
  } else {
    return l;
  }
}
