#pragma once
/// @file
/// An object model using ST references for mutable state: objects are
/// records of methods closing over their references (after OOHaskell,
/// https://github.com/nkaretnikov/OOHaskell/blob/master/samples/SimpleST.hs).
/// The account invariant -- the balance is never negative -- holds after
/// construction and is preserved by every method (`spec` lemmas).

#include "fn.h"
#include <crane_itree.h>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>

struct Point;
struct Account;
struct BankAccountCollection;

/// Every definitions and early properties about binary integers
/// are placed in a module `Z` for qualification purpose.
struct Z {};

struct Point {
  crane::fn<int64_t(std::monostate)> getX;
  crane::fn<void(int64_t)> moveD;
  crane::fn<int64_t(std::monostate)> offsetX;
};

struct Account {
  crane::fn<int64_t(std::monostate)> getBalance;
  crane::fn<int64_t(uint64_t)> deposit;
  crane::fn<std::optional<int64_t>(int64_t)> withdraw;
};

struct BankAccountCollection {
  Account checking;
  Account saving;
};

std::pair<std::pair<int64_t, int64_t>, int64_t> testtoST1_ext();
std::pair<std::pair<std::pair<int64_t, int64_t>, int64_t>, int64_t>
testtoST2_ext();
std::pair<std::pair<std::pair<int64_t, int64_t>, bool>, int64_t>
acc_test1_ext();
std::pair<std::pair<std::pair<int64_t, bool>, int64_t>, int64_t>
acc_test2_ext();
std::pair<std::pair<std::pair<int64_t, bool>, int64_t>, int64_t>
bankacc_test1_ext();
