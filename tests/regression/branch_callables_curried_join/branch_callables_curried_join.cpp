#include "branch_callables_curried_join.h"

uint64_t BranchCallablesCurriedJoin::t(const List<uint64_t> &l) {
  crane::fn<bool(uint64_t, BranchCallablesCurriedJoin::pt)> w;
  auto _cs = l.length();
  if (_cs == 0) {
    w = [](uint64_t, BranchCallablesCurriedJoin::pt) { return true; };
  } else {
    crane::fn<bool(bool, BranchCallablesCurriedJoin::pt)> cf =
        [](bool, BranchCallablesCurriedJoin::pt) { return false; };
    crane::fn<bool(uint64_t)> cg = [](uint64_t) { return true; };
    w = [=, cf = std::move(cf), cg = std::move(cg)](
        uint64_t c,
        const BranchCallablesCurriedJoin::pt &x) { return cf(cg(c), x); };
  }
  if (w(UINT64_C(0), pt{UINT64_C(0), true})) {
    return 1;
  }
  return 2;
}

uint64_t BranchCallablesCurriedJoin::t2(const List<uint64_t> &l) {
  return l.template fold_left<crane::fn<uint64_t(int64_t, bool)>>(
      [](crane::fn<uint64_t(int64_t, bool)> acc,
         uint64_t x) -> crane::fn<uint64_t(int64_t, bool)> {
        if (x == 0) {
          return [](int64_t, bool b) -> uint64_t {
            if (b) {
              return 1;
            }
            return 0;
          };
        }
        crane::fn<uint64_t(uint64_t, bool)> cf =
            [](uint64_t n, bool) { return n; };
        return [=, acc = std::move(acc), cf = std::move(cf)](int64_t z,
                                                             bool x0) {
          return cf(acc(z, false), x0);
        };
      },
      [](int64_t, bool) { return UINT64_C(7); })(INT64_C(3), true);
}

uint64_t BranchCallablesCurriedJoin::v3(std::optional<uint64_t> x) {
  std::pair<uint64_t, crane::fn<uint64_t(uint64_t)>> p = [&]() {
    auto &&_sv = [&]() -> BranchCallablesCurriedJoin::tree {
      if (x.has_value()) {
        const uint64_t &o = *x;
        return tree::leaf().tins(o);
      }
      return tree::leaf();
    }();
    if (std::holds_alternative<BranchCallablesCurriedJoin::tree::Leaf>(_sv.v())) {
      return std::make_pair(UINT64_C(0), crane::fn<uint64_t(uint64_t)>([](
                                             uint64_t) {
                                           return UINT64_C(0);
                                         }));
    } else {
      const auto &[_, v, _] =
          std::get<BranchCallablesCurriedJoin::tree::Node>(_sv.v());
      return std::make_pair(v, crane::fn<uint64_t(uint64_t)>([]() {
        auto go = [](List<uint64_t> l, crane::fn<uint64_t(uint64_t)> acc,
                     uint64_t x0) -> uint64_t {
          // Tail recursion as a loop.
          List<uint64_t> cur_l = std::move(l);
          while (true) {
            if (std::holds_alternative<List<uint64_t>::Nil>(cur_l.v_mut())) {
              return acc(x0);
            } else {
              auto &[_, r] = std::get<List<uint64_t>::Cons>(cur_l.v_mut());
              cur_l = List<uint64_t>(*r);
            }
          }
        };
        return [=](uint64_t _pa0) {
          return go(
              List<uint64_t>::nil(),
              [](uint64_t) { return UINT64_C(0); },
              _pa0);
        };
      }()));
    }
  }();
  return p.first + p.second(UINT64_C(1));
}

uint64_t BranchCallablesCurriedJoin::f1(
    const BranchCallablesCurriedJoin::ptree<std::pair<uint64_t, uint64_t>> &,
    uint64_t x, const BranchCallablesCurriedJoin::tree &x0) {
  return []() {
    auto go =
        [](List<bool> l,
           crane::fn<uint64_t(uint64_t, BranchCallablesCurriedJoin::tree)>,
           uint64_t, BranchCallablesCurriedJoin::tree) -> uint64_t {
          // Tail recursion as a loop.
          List<bool> cur_l = std::move(l);
          while (true) {
            if (std::holds_alternative<List<bool>::Nil>(cur_l.v_mut())) {
              return 0;
            } else {
              auto &[_, r] = std::get<List<bool>::Cons>(cur_l.v_mut());
              const List<bool> &r_value = *r;
              cur_l = List<bool>(r_value);
            }
          }
        };
    return [=](uint64_t _pa0, BranchCallablesCurriedJoin::tree _pa1) {
      return go(
          List<bool>::nil(),
          []() {
            crane::fn<uint64_t(BranchCallablesCurriedJoin::tree,
                               BranchCallablesCurriedJoin::tree)> cf =
                [](BranchCallablesCurriedJoin::tree,
                   BranchCallablesCurriedJoin::tree) { return UINT64_C(0); };
            crane::fn<BranchCallablesCurriedJoin::tree(uint64_t)> cg =
                [](uint64_t) { return tree::leaf(); };
            return [=, cf = std::move(cf), cg = std::move(cg)](
                uint64_t c,
                const BranchCallablesCurriedJoin::tree &x1) {
              return cf(cg(c), x1);
            };
          }(),
          _pa0,
          _pa1);
    };
  }()(x, x0);
}

std::pair<uint64_t,
          crane::fn<String(BranchCallablesCurriedJoin::ptree<bool>, bool)>>
BranchCallablesCurriedJoin::v10(const List<uint64_t> &l) {
  return std::make_pair(
      UINT64_C(0), crane::fn<
                       String(BranchCallablesCurriedJoin::ptree<bool>, bool)>(
                       [&]()
                           -> crane::fn<String(BranchCallablesCurriedJoin::ptree<bool>, bool)> {
                         auto &&_sv =
                             l.template map<BranchCallablesCurriedJoin::tree>(
                                 [](uint64_t) { return tree::leaf(); });
                         if (std::holds_alternative<
                                 List<BranchCallablesCurriedJoin::tree>::Nil>(
                                 _sv.v())) {
                           return [](BranchCallablesCurriedJoin::ptree<bool>,
                                     bool) { return String::emptystring(); };
                         } else {
                           crane::fn<String(uint64_t, bool)> cf =
                               [](uint64_t, bool) {
                                 return String::string0(
                                     Ascii::ascii0(true, false, false, false,
                                                   false, true, true, false),
                                     String::emptystring());
                               };
                           return [=, cf = std::move(cf)](
                               BranchCallablesCurriedJoin::ptree<bool>,
                               bool x) { return cf(UINT64_C(0), x); };
                         }
                       }()));
}

uint64_t BranchCallablesCurriedJoin::v11(const List<uint64_t> &l) {
  return app2([&]() {
    auto _pa0 = v10(l);
    return [=](BranchCallablesCurriedJoin::ptree<bool> _x0,
               bool _x1) -> String { return _pa0.second(_x0, _x1); };
  }());
}

uint64_t BranchCallablesCurriedJoin::v12(const List<uint64_t> &l) {
  return app2(l.template map<BranchCallablesCurriedJoin::tree>(
      [](uint64_t) { return tree::leaf(); })
                  .template fold_left<
      crane::fn<String(BranchCallablesCurriedJoin::ptree<bool>, bool)>>(
      [](crane::fn<String(BranchCallablesCurriedJoin::ptree<bool>, bool)>,
         const BranchCallablesCurriedJoin::tree &x)
          -> crane::fn<String(BranchCallablesCurriedJoin::ptree<bool>, bool)> {
        if (std::holds_alternative<BranchCallablesCurriedJoin::tree::Leaf>(
                x.v())) {
          return [](BranchCallablesCurriedJoin::ptree<bool>, bool) {
            return String::emptystring();
          };
        } else {
          crane::fn<String(uint64_t, bool)> cf = [](uint64_t, bool) {
            return String::string0(Ascii::ascii0(true, false, false, false,
                                                 false, true, true, false),
                                   String::emptystring());
          };
          return [=, cf = std::move(cf)](
              BranchCallablesCurriedJoin::ptree<bool>,
              bool x0) { return cf(UINT64_C(0), x0); };
        }
      },
      [](BranchCallablesCurriedJoin::ptree<bool>, bool) {
        return String::string0(
            Ascii::ascii0(false, true, false, true, true, true, true, false),
            String::emptystring());
      }));
}
