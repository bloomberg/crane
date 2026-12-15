#pragma once
#include <string>
#include <vector>
inline std::vector<std::string> &outs_seen() { static std::vector<std::string> v; return v; }
inline void out_impl(const std::string &s) { outs_seen().push_back(s); }
