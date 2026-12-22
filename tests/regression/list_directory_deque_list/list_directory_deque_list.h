#pragma once
/// @file
/// `list_directory` with lists mapped to `std::deque`: the entries are put in
/// the program's own list type, through `crane::push_front`. Expected: `t = 1`,
/// the folder exists.

#include <crane_list.h>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <filesystem>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>

struct ListDirectoryDequeList {
  static uint64_t t();
};
