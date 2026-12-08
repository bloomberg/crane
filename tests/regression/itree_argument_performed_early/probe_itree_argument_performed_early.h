#pragma once
inline int probe_count = 0;
inline void probe() { ++probe_count; }
template <typename T> void probe_with(const T &) { probe(); }
