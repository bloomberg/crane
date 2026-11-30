#pragma once
/// @file
/// A loopified function methodified onto `String`.  The resume frame declares
/// the saved receiver as a pointer but the value pushed into it is an object:
///
/// {v
/// no viable conversion from 'const String' to 'const String *'
/// member reference type 'const String *' is a pointer; did you mean to use
/// '-\>'?
/// v}
///
/// `concat`'s calls pass its receiver back unchanged, so its frames no
/// longer save it at all; `mem_safety_probe24` saves a receiver that
/// varies.

#include "crane_fn.h"
#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename A> struct List;
struct Ascii;
struct String;

struct LoopifyFrameReceiverPtr {
  static String f(const List<String> &l);
};

/// Polymorphic lists and some operations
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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
          }
        }()) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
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
};

/// Definition of ascii character as a 8 bits constructor
struct Ascii {
  // DATA
  bool a0;
  bool a1;
  bool a2;
  bool a3;
  bool a4;
  bool a5;
  bool a6;
  bool a7;

  // ACCESSORS
  Ascii clone() const { return {a0, a1, a2, a3, a4, a5, a6, a7}; }

  // CREATORS
  static Ascii ascii0(bool a0, bool a1, bool a2, bool a3, bool a4, bool a5,
                      bool a6, bool a7) {
    return {a0, a1, a2, a3, a4, a5, a6, a7};
  }
};

/// Implementation of string as list of ascii characters
struct String {
  // TYPES
  struct EmptyString {};

  struct String0 {
    Ascii a0;
    std::shared_ptr<String> a1;
  };

  using variant_t = std::variant<EmptyString, String0>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  String() {}

  explicit String(EmptyString _v) : v_(_v) {}

  explicit String(String0 _v) : v_(std::move(_v)) {}

  static String emptystring() { return String(EmptyString{}); }

  static String string0(Ascii a0, crane::shared_child_slot<String> a1) {
    return String(String0{std::move(a0), a1.take()});
  }

  // MANIPULATORS
  ~String() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<String> {
      if (auto *_alt = std::get_if<String0>(&_v)) {
        if (_alt->a1 && _alt->a1.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a1);
        }
      }
      return nullptr;
    };
    std::shared_ptr<String> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  String(const String &) = default;
  String &operator=(const String &) = default;
  String(String &&) = default;
  String &operator=(String &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  String append(String s2) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<String> _root{};
    std::shared_ptr<String> *_write = nullptr;
    const String *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename String::EmptyString>(_sv.v())) {
        auto _value = std::move(s2);
        (_write ? *(*_write = std::make_shared<String>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0, a1] = std::get<typename String::String0>(_sv.v());
        auto _cell = typename String::String0(a0, nullptr);
        String &_node =
            (_write ? *(*_write = std::make_shared<String>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename String::String0>(_node.v_mut()).a1;
        _loop_self = crane_raw(a1);
        continue;
      }
    }
    return std::move(*_root);
  }

  /// `concat sep sl` concatenates the list of strings `sl`, inserting
  /// the separator string `sep` between each.
  String concat(const List<String> &ls) const {
    const String *_self = this;

    // Explicit stack replaces the non-tail recursion of concat: _call frames
    // are pending calls, _after frames resume a caller.
    struct _call {
      const List<String> *ls;
    };

    struct _after_concat_in_Cons {
      String a0;
    };

    using _frame = std::variant<_call, _after_concat_in_Cons>;
    String _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&ls});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<String> &ls = *_f.ls;
        if (std::holds_alternative<typename List<String>::Nil>(ls.v())) {
          _result = String::emptystring();
        } else {
          const auto &[a0, a1] = std::get<typename List<String>::Cons>(ls.v());
          auto &&_sv = *a1;
          if (std::holds_alternative<typename List<String>::Nil>(_sv.v())) {
            _result = std::move(a0);
          } else {
            _stack.emplace_back(_after_concat_in_Cons{a0});
            _stack.emplace_back(_call{crane_raw(a1)});
          }
        }
      } else {
        auto _f = std::move(std::get<_after_concat_in_Cons>(_popped));
        _stack.pop_back();
        String a0 = std::move(_f.a0);
        _result = a0.append(_self->append(std::move(_result)));
      }
    }
    return _result;
  }
};
