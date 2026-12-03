#include "reuse_lambda_capture.h"

uint64_t ReuseLambdaCapture::length(const ReuseLambdaCapture::mylist &l) {
  if (std::holds_alternative<ReuseLambdaCapture::mylist::Mynil>(l.v())) {
    return 0;
  }
  const auto &[_, t] = std::get<ReuseLambdaCapture::mylist::Mycons>(l.v());
  return 1 + length(*t);
}

ReuseLambdaCapture::mylist
ReuseLambdaCapture::add_length_to_each(const ReuseLambdaCapture::mylist &l,
                                       bool b) {
  if (b) {
    if (std::holds_alternative<ReuseLambdaCapture::mylist::Mynil>(l.v())) {
      return mylist::mynil();
    }
    const auto &[h, t] = std::get<ReuseLambdaCapture::mylist::Mycons>(l.v());
    return mylist::mycons(
        h + 1, map([=, l = l](uint64_t x) { return x + length(l); }, *t));
  } else {
    return l;
  }
}
