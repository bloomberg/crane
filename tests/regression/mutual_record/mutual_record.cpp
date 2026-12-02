#include "mutual_record.h"

uint64_t MutualRecord::dept_id(const MutualRecord::department &d) {
  const auto &[id, _] =
      std::get<MutualRecord::department::Mk_department>(d.v());
  return id;
}

List<MutualRecord::employee>
MutualRecord::dept_employees(const MutualRecord::department &d) {
  const auto &[_, emps] =
      std::get<MutualRecord::department::Mk_department>(d.v());
  return *emps;
}

uint64_t MutualRecord::emp_id(const MutualRecord::employee &e) {
  const auto &[id, _] = std::get<MutualRecord::employee::Mk_employee>(e.v());
  return id;
}

uint64_t MutualRecord::emp_salary(const MutualRecord::employee &e) {
  const auto &[_, sal] = std::get<MutualRecord::employee::Mk_employee>(e.v());
  return sal;
}

uint64_t MutualRecord::dept_total_salary(const MutualRecord::department &d) {
  const auto &[_, emps] =
      std::get<MutualRecord::department::Mk_department>(d.v());
  return emp_list_salary(*emps);
}

uint64_t MutualRecord::emp_list_salary(const List<MutualRecord::employee> &l) {
  if (std::holds_alternative<List<MutualRecord::employee>::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[e, rest] = std::get<List<MutualRecord::employee>::Cons>(l.v());
    return emp_salary(e) + emp_list_salary(*rest);
  }
}

uint64_t MutualRecord::dept_count(const MutualRecord::department &d) {
  const auto &[_, emps] =
      std::get<MutualRecord::department::Mk_department>(d.v());
  return emp_list_count(*emps);
}

uint64_t MutualRecord::emp_list_count(const List<MutualRecord::employee> &l) {
  if (std::holds_alternative<List<MutualRecord::employee>::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[_, rest] = std::get<List<MutualRecord::employee>::Cons>(l.v());
    return 1 + emp_list_count(*rest);
  }
}
