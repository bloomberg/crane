#include "sigt_leaf_forward_topfn.h"

bool wrap_string(const std::string &s) { return s == s; }

domty garg(uint64_t n) {
  if (n == 0) {
    return std::make_pair(
        crane::obj(
            std::string(1,
                        static_cast<char>((false ? 1 : 0) | (false ? 2 : 0) |
                                          (false ? 4 : 0) | (true ? 8 : 0) |
                                          (false ? 16 : 0) | (true ? 32 : 0) |
                                          (true ? 64 : 0) |
                                          (false ? 128 : 0))) +
            std::string(1,
                        static_cast<char>((true ? 1 : 0) | (false ? 2 : 0) |
                                          (false ? 4 : 0) | (true ? 8 : 0) |
                                          (false ? 16 : 0) | (true ? 32 : 0) |
                                          (true ? 64 : 0) |
                                          (false ? 128 : 0))) +
            std::string()),
        crane::obj(std::monostate{}));
  }
  return std::make_pair(crane::obj(UINT64_C(0)), crane::obj(std::monostate{}));
}

bool run(const SigT<std::pair<uint64_t, List<uint64_t>>,
                    std::pair<crane::obj, crane::obj>> &e) {
  const auto &[x, fg] = e;
  const auto &[n, _] = x;
  const auto &[f, _] = fg;
  if (crane::any_cast<bool>(
          crane::any_cast<crane::fn<crane::obj(crane::obj)>>(f)(garg(n)))) {
    return true;
  }
  return false;
}

bool check() { return run(my_entry); }
