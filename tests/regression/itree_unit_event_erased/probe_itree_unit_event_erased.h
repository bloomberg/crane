#pragma once
inline int probe_count = 0;
inline void probe() { ++probe_count; }
inline bool probe_bool() { probe(); return true; }
