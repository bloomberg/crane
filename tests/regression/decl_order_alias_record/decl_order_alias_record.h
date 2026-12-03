#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

enum class Cop { CEQ, CLT };

template <typename target> struct Instr {
  // TYPES
  struct IGo {
    target a0;
  };

  struct ICmp {
    Cop a0;
  };

  struct IStop {};

  using variant_t = std::variant<IGo, ICmp, IStop>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Instr() {}

  explicit Instr(IGo _v) : v_(std::move(_v)) {}

  explicit Instr(ICmp _v) : v_(std::move(_v)) {}

  explicit Instr(IStop _v) : v_(_v) {}

  static Instr<target> igo(target a0) {
    return Instr<target>(IGo{std::move(a0)});
  }

  static Instr<target> icmp(Cop a0) { return Instr<target>(ICmp{a0}); }

  static Instr<target> istop() { return Instr<target>(IStop{}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

using final_instr = Instr<uint64_t>;

struct prog {
  List<final_instr> code;
  uint64_t nregs;
};

/// A record holding a list of an alias of a parameterised inductive, where the
/// inductive depends on an enum declared before it.
///
/// The header must declare `struct Instr` and `using final_instr` before
/// `struct prog`. Crane used to emit `struct prog` first ("use of undeclared
/// identifier 'final_instr'"): it placed a whole Kahn layer of inductives per
/// round, which moved `instr` behind `prog`, and it did not follow `prog`'s
/// dependency on `instr` through the alias.
const prog sample =
    prog{
        List<Instr<uint64_t>>::of(
            {Instr<uint64_t>::igo(3), Instr<uint64_t>::icmp(Cop::CEQ),
             Instr<uint64_t>::istop()}),
        2};
const uint64_t sample_size = sample.code.length();
const uint64_t sample_regs = sample.nregs;
