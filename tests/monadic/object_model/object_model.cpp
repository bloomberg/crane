#include "object_model.h"

std::pair<std::pair<int64_t, int64_t>, int64_t> testtoST1_ext() {
  int64_t ref = 1;
  int64_t a = ref;
  int64_t move_amt = 2;
  ref = static_cast<int64_t>(static_cast<uint64_t>(ref) +
                             static_cast<uint64_t>(move_amt));
  int64_t c = static_cast<int64_t>(static_cast<uint64_t>(ref) - 1);
  return std::make_pair(std::make_pair(a, ref), c);
}

std::pair<std::pair<std::pair<int64_t, int64_t>, int64_t>, int64_t>
testtoST2_ext() {
  int64_t ref = 1;
  int64_t ref0 = 10;
  int64_t b = ref0;
  ref0 = static_cast<int64_t>(static_cast<uint64_t>(ref0) +
                              static_cast<uint64_t>(ref));
  return std::make_pair(std::make_pair(std::make_pair(ref, b), ref), ref0);
}

std::pair<std::pair<std::pair<int64_t, int64_t>, bool>, int64_t>
acc_test1_ext() {
  std::shared_ptr<int64_t> bal_ref = std::make_shared<int64_t>(INT64_C(100));
  Account acc =
      Account{
          [=](std::monostate) { return *bal_ref; },
          [=](uint64_t amt) {
            int64_t bal = *bal_ref;
            *bal_ref = static_cast<int64_t>(
                static_cast<uint64_t>(bal) +
                static_cast<uint64_t>(static_cast<int64_t>(amt)));
            return static_cast<int64_t>(
                static_cast<uint64_t>(bal) +
                static_cast<uint64_t>(static_cast<int64_t>(amt)));
          },
          [=](int64_t amt) {
            int64_t bal = *bal_ref;
            if (static_cast<int64_t>(static_cast<uint64_t>(bal) -
                                     static_cast<uint64_t>(amt)) <
                0) {
              return std::optional<int64_t>();
            }
            *bal_ref = static_cast<int64_t>(static_cast<uint64_t>(bal) -
                                            static_cast<uint64_t>(amt));
            return std::make_optional<int64_t>(static_cast<int64_t>(
                static_cast<uint64_t>(bal) - static_cast<uint64_t>(amt)));
          }};
  int64_t a = acc.getBalance(std::monostate{});
  int64_t b = acc.deposit(UINT64_C(50));
  std::optional<int64_t> c = acc.withdraw(INT64_C(160));
  int64_t d = std::move(acc).getBalance(std::monostate{});
  return std::make_pair(
      std::make_pair(std::make_pair(a, b), [&]() -> bool {
        if (c.has_value()) {
          return true;
        }
        return false;
      }()),
      d);
}

std::pair<std::pair<std::pair<int64_t, bool>, int64_t>, int64_t>
acc_test2_ext() {
  std::shared_ptr<int64_t> bal_ref = std::make_shared<int64_t>(INT64_C(100));
  Account acc1 =
      Account{
          [=](std::monostate) { return *bal_ref; },
          [=](uint64_t amt) {
            int64_t bal = *bal_ref;
            *bal_ref = static_cast<int64_t>(
                static_cast<uint64_t>(bal) +
                static_cast<uint64_t>(static_cast<int64_t>(amt)));
            return static_cast<int64_t>(
                static_cast<uint64_t>(bal) +
                static_cast<uint64_t>(static_cast<int64_t>(amt)));
          },
          [=](int64_t amt) {
            int64_t bal = *bal_ref;
            if (static_cast<int64_t>(static_cast<uint64_t>(bal) -
                                     static_cast<uint64_t>(amt)) <
                0) {
              return std::optional<int64_t>();
            }
            *bal_ref = static_cast<int64_t>(static_cast<uint64_t>(bal) -
                                            static_cast<uint64_t>(amt));
            return std::make_optional<int64_t>(static_cast<int64_t>(
                static_cast<uint64_t>(bal) - static_cast<uint64_t>(amt)));
          }};
  std::shared_ptr<int64_t> bal_ref0 = std::make_shared<int64_t>(INT64_C(150));
  Account acc2 =
      Account{
          [=](std::monostate) { return *bal_ref0; },
          [=](uint64_t amt) {
            int64_t bal = *bal_ref0;
            *bal_ref0 = static_cast<int64_t>(
                static_cast<uint64_t>(bal) +
                static_cast<uint64_t>(static_cast<int64_t>(amt)));
            return static_cast<int64_t>(
                static_cast<uint64_t>(bal) +
                static_cast<uint64_t>(static_cast<int64_t>(amt)));
          },
          [=](int64_t amt) {
            int64_t bal = *bal_ref0;
            if (static_cast<int64_t>(static_cast<uint64_t>(bal) -
                                     static_cast<uint64_t>(amt)) <
                0) {
              return std::optional<int64_t>();
            }
            *bal_ref0 = static_cast<int64_t>(static_cast<uint64_t>(bal) -
                                             static_cast<uint64_t>(amt));
            return std::make_optional<int64_t>(static_cast<int64_t>(
                static_cast<uint64_t>(bal) - static_cast<uint64_t>(amt)));
          }};
  int64_t a = acc1.getBalance(std::monostate{});
  std::optional<int64_t> result = acc1.withdraw(a);
  if (result.has_value()) {
    const int64_t &z = *result;
    if (z == 0) {
      int64_t b = std::move(acc2).deposit(static_cast<uint64_t>(a < 0 ? 0 : a));
      int64_t c = std::move(acc1).getBalance(std::monostate{});
      return std::make_pair(std::make_pair(std::make_pair(a, true), b), c);
    }
    if (z > 0) {
      int64_t b = std::move(acc2).getBalance(std::monostate{});
      int64_t c = std::move(acc1).getBalance(std::monostate{});
      return std::make_pair(std::make_pair(std::make_pair(a, false), b), c);
    } else {
      int64_t b = std::move(acc2).getBalance(std::monostate{});
      int64_t c = std::move(acc1).getBalance(std::monostate{});
      return std::make_pair(std::make_pair(std::make_pair(a, false), b), c);
    }
  } else {
    int64_t b = std::move(acc2).getBalance(std::monostate{});
    int64_t c = std::move(acc1).getBalance(std::monostate{});
    return std::make_pair(std::make_pair(std::make_pair(a, false), b), c);
  }
}

std::pair<std::pair<std::pair<int64_t, bool>, int64_t>, int64_t>
bankacc_test1_ext() {
  std::shared_ptr<int64_t> bal_ref = std::make_shared<int64_t>(INT64_C(100));
  Account checking_ =
      Account{
          [=](std::monostate) { return *bal_ref; },
          [=](uint64_t amt) {
            int64_t bal = *bal_ref;
            *bal_ref = static_cast<int64_t>(
                static_cast<uint64_t>(bal) +
                static_cast<uint64_t>(static_cast<int64_t>(amt)));
            return static_cast<int64_t>(
                static_cast<uint64_t>(bal) +
                static_cast<uint64_t>(static_cast<int64_t>(amt)));
          },
          [=](int64_t amt) {
            int64_t bal = *bal_ref;
            if (static_cast<int64_t>(static_cast<uint64_t>(bal) -
                                     static_cast<uint64_t>(amt)) <
                0) {
              return std::optional<int64_t>();
            }
            *bal_ref = static_cast<int64_t>(static_cast<uint64_t>(bal) -
                                            static_cast<uint64_t>(amt));
            return std::make_optional<int64_t>(static_cast<int64_t>(
                static_cast<uint64_t>(bal) - static_cast<uint64_t>(amt)));
          }};
  std::shared_ptr<int64_t> bal_ref0 = std::make_shared<int64_t>(INT64_C(150));
  Account saving_ =
      Account{
          [=](std::monostate) { return *bal_ref0; },
          [=](uint64_t amt) {
            int64_t bal = *bal_ref0;
            *bal_ref0 = static_cast<int64_t>(
                static_cast<uint64_t>(bal) +
                static_cast<uint64_t>(static_cast<int64_t>(amt)));
            return static_cast<int64_t>(
                static_cast<uint64_t>(bal) +
                static_cast<uint64_t>(static_cast<int64_t>(amt)));
          },
          [=](int64_t amt) {
            int64_t bal = *bal_ref0;
            if (static_cast<int64_t>(static_cast<uint64_t>(bal) -
                                     static_cast<uint64_t>(amt)) <
                0) {
              return std::optional<int64_t>();
            }
            *bal_ref0 = static_cast<int64_t>(static_cast<uint64_t>(bal) -
                                             static_cast<uint64_t>(amt));
            return std::make_optional<int64_t>(static_cast<int64_t>(
                static_cast<uint64_t>(bal) - static_cast<uint64_t>(amt)));
          }};
  BankAccountCollection acc =
      BankAccountCollection{std::move(checking_), std::move(saving_)};
  int64_t a = acc.checking.getBalance(std::monostate{});
  std::optional<int64_t> result = acc.checking.withdraw(a);
  if (result.has_value()) {
    const int64_t &z = *result;
    if (z == 0) {
      int64_t b = acc.saving.deposit(static_cast<uint64_t>(a < 0 ? 0 : a));
      int64_t c = std::move(acc).checking.getBalance(std::monostate{});
      return std::make_pair(std::make_pair(std::make_pair(a, true), b), c);
    }
    if (z > 0) {
      int64_t b = acc.checking.getBalance(std::monostate{});
      int64_t c = std::move(acc).saving.getBalance(std::monostate{});
      return std::make_pair(std::make_pair(std::make_pair(a, false), b), c);
    } else {
      int64_t b = acc.checking.getBalance(std::monostate{});
      int64_t c = std::move(acc).saving.getBalance(std::monostate{});
      return std::make_pair(std::make_pair(std::make_pair(a, false), b), c);
    }
  } else {
    int64_t b = acc.checking.getBalance(std::monostate{});
    int64_t c = std::move(acc).saving.getBalance(std::monostate{});
    return std::make_pair(std::make_pair(std::make_pair(a, false), b), c);
  }
}
