#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <type_traits>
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
};

struct MutualRecord {
  struct department;
  struct employee;

  struct department {
    // TYPES
    struct Mk_department {
      uint64_t a0;
      std::shared_ptr<List<employee>> a1;
    };

    using variant_t = std::variant<Mk_department>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    department() {}

    explicit department(Mk_department _v) : v_(std::move(_v)) {}

    static department mk_department(uint64_t a0, List<employee> a1) {
      return department(
          Mk_department{a0, std::make_shared<List<employee>>(std::move(a1))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct employee {
    // TYPES
    struct Mk_employee {
      uint64_t a0;
      uint64_t a1;
    };

    using variant_t = std::variant<Mk_employee>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    employee() {}

    explicit employee(Mk_employee _v) : v_(std::move(_v)) {}

    static employee mk_employee(uint64_t a0, uint64_t a1) {
      return employee(Mk_employee{a0, a1});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
  static P department_rect(F &&mk_department0, const department &d) {
    const auto &[n, l] = std::get<department::Mk_department>(d.v());
    return mk_department0(n, *l);
  }

  template <typename P, typename F>
  static P department_rec(F &&mk_department0, const department &d) {
    return department_rect<P>(mk_department0, d);
  }

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const uint64_t &, const uint64_t &>
  static P employee_rect(F &&mk_employee0, const employee &e) {
    const auto &[n, n0] = std::get<employee::Mk_employee>(e.v());
    return mk_employee0(n, n0);
  }

  template <typename P, typename F>
  static P employee_rec(F &&mk_employee0, const employee &e) {
    return employee_rect<P>(mk_employee0, e);
  }

  static uint64_t dept_id(const department &d);
  static List<employee> dept_employees(const department &d);
  static uint64_t emp_id(const employee &e);
  static uint64_t emp_salary(const employee &e);
  static uint64_t dept_total_salary(const department &d);
  static uint64_t emp_list_salary(const List<employee> &l);
  static uint64_t dept_count(const department &d);
  static uint64_t emp_list_count(const List<employee> &l);
  static inline const employee emp1 = employee::mk_employee(1, 50);
  static inline const employee emp2 = employee::mk_employee(2, 60);
  static inline const employee emp3 = employee::mk_employee(3, 70);
  static inline const department test_dept =
      department::mk_department(100, List<employee>::of({emp1, emp2, emp3}));
  static inline const uint64_t test_total_salary = dept_total_salary(test_dept);
  static inline const uint64_t test_dept_count = dept_count(test_dept);
  static inline const uint64_t test_dept_id = dept_id(test_dept);
};
