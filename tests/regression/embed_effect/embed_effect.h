#pragma once
/// @file
/// Regression test: embed-based custom itree smart constructors must
/// extract to valid C++ when the effect inductive has a custom extraction
/// mapping, without needing an operation mapping for each smart
/// constructor.

#include <cstdint>
#include <embed_effect_helper.h>
#include <string>
#include <string_view>
#include <variant>

void bug_create(const std::string &title);
int64_t bug_read();
int64_t bug_main();
