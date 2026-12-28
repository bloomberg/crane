#pragma once


// crane::small_vector<T, N> -- a minimal small-buffer-optimized stack used
// by Crane's generated iterative-destructor "drain" worklists (see
// gen_decls.ml's mk_ctor_drain) and similar shallow, LIFO-only worklists.
//
// Rationale: destructor drain worklist depth tracks tree *height*, not tree
// *size*, so in the overwhelming majority of real inputs the worklist never
// holds more than a handful of pending nodes at once. Previously this was a
// plain std::vector<T> with reserve(8), which still performs exactly one
// heap allocation per destructor invocation even when the worklist never
// exceeds a couple of elements. small_vector keeps the first N elements in
// inline storage (no heap allocation at all) and only moves to the heap
// once more than N elements are live simultaneously.
//
// The same reasoning applies to loopify's frame stack (make_loop_and_return):
// a loopified function pushes one frame per level of the recursion it
// replaced, so shallow recursions -- the common case -- never leave inline
// storage, where a std::vector always paid one heap allocation per call.
// N is 32 for all but wide elements: a balanced tree of a few billion nodes,
// or a random search tree of tens of thousands, stays inline.
//
// The inline storage takes at most inline_bytes, however wide T is: it lies
// in the native frame of the function whose stack it is, which 32 frames
// each saving a large record by value would overflow.  A T wider than that
// has none, and its first element is on the heap.
//
// The stack is three pointers into one buffer, the inline one or a heap one,
// so [back], [pop_back] and [emplace_back] are pointer bumps with no test of
// which buffer is in use; only a full buffer takes the out-of-line path,
// which doubles it.
//
// This type is intentionally minimal: it supports exactly the operations
// the drain-worklist and frame-stack codegen use (push_back, emplace_back,
// back, pop_back, empty) and nothing else. It is not copyable (not needed by
// any generated use site); it is not intended as a general-purpose container.
//
// Correctness note: T is typically crane::rc<T'> (a refcounted pointer) or
// std::any wrapping one. Growing move-constructs every element into the new
// buffer and then destroys (never copies) the old one, so each logical
// element's ownership/refcount is transferred exactly once at every step --
// no double-decrement, no leak.

#include <cstddef>
#include <memory>
#include <new>
#include <utility>

namespace crane {

inline constexpr std::size_t inline_bytes = 8192;

template <typename T>
inline constexpr std::size_t inline_elements = sizeof(T) * 32 <= inline_bytes ? 32 : inline_bytes / sizeof(T);

template <typename T, std::size_t N = inline_elements<T>> class small_vector {
public:
  small_vector() noexcept : begin_(inline_ptr()), end_(begin_), cap_(begin_ + N) {}

  small_vector(const small_vector &) = delete;
  small_vector &operator=(const small_vector &) = delete;
  small_vector(small_vector &&) = delete;
  small_vector &operator=(small_vector &&) = delete;

  ~small_vector() {
    std::destroy(begin_, end_);
    if (begin_ != inline_ptr()) release(begin_);
  }

  bool empty() const noexcept { return end_ == begin_; }

  void push_back(T &&v) { emplace_back(std::move(v)); }

  template <typename... Args> void emplace_back(Args &&...args) {
    if (end_ == cap_) [[unlikely]] grow();
    ::new (static_cast<void *>(end_)) T(std::forward<Args>(args)...);
    ++end_;
  }

  T &back() noexcept { return end_[-1]; }

  void pop_back() noexcept {
    --end_;
    end_->~T();
  }

private:
  T *inline_ptr() noexcept { return std::launder(reinterpret_cast<T *>(inline_storage_)); }

  static void release(T *p) noexcept { ::operator delete(p, std::align_val_t{alignof(T)}); }

  [[gnu::noinline]] void grow() {
    std::size_t n = static_cast<std::size_t>(end_ - begin_);
    std::size_t cap = n == 0 ? 1 : 2 * n;
    T *fresh = static_cast<T *>(::operator new(cap * sizeof(T), std::align_val_t{alignof(T)}));
    std::uninitialized_move(begin_, end_, fresh);
    std::destroy(begin_, end_);
    if (begin_ != inline_ptr()) release(begin_);
    begin_ = fresh;
    end_ = fresh + n;
    cap_ = fresh + cap;
  }

  T *begin_;
  T *end_;
  T *cap_;
  alignas(T) unsigned char inline_storage_[N == 0 ? 1 : N * sizeof(T)];
};

// The frame stack of a loop whose body calls the function the loop is in: a
// tree walk looping over each node's children.  Every level of that native
// recursion holds one, so it keeps only a few elements inline, for the short
// lists that are most of them, rather than 32 at each level of the tree.
inline constexpr std::size_t nested_inline_bytes = 128;

template <typename T>
using nested_stack = small_vector<T, (sizeof(T) * 4 <= nested_inline_bytes ? 4 : nested_inline_bytes / sizeof(T))>;

} // namespace crane
