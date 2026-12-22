#include "reuse_forced_views.h"

ReuseForcedViews::tree ReuseForcedViews::smash(ReuseForcedViews::tree t,
                                               ReuseForcedViews::tree u) {
  // Reuse the matched cell in place when this is its only owner; otherwise
  // rebuild.
  if (t.v().index() == 1) {
    if (std::get<ReuseForcedViews::tree::Node>(t.v_mut()).a1.use_count() == 1) {
      uint64_t x =
          std::move(std::get<ReuseForcedViews::tree::Node>(t.v_mut()).a0);
      ReuseForcedViews::tree t1 =
          std::move(*std::get<ReuseForcedViews::tree::Node>(t.v_mut()).a1);
      ReuseForcedViews::tree t0 =
          *std::get<ReuseForcedViews::tree::Node>(t.v_mut()).a2;
      if (std::holds_alternative<ReuseForcedViews::tree::Node>(t0.v())) {
        return tree::leaf();
      }
      // Reuse the matched cell in place when this is its only owner; otherwise
      // rebuild.
      if (u.v().index() == 1) {
        if (std::get<ReuseForcedViews::tree::Node>(u.v_mut()).a1.use_count() ==
            1) {
          uint64_t y =
              std::move(std::get<ReuseForcedViews::tree::Node>(u.v_mut()).a0);
          ReuseForcedViews::tree u1 =
              std::move(*std::get<ReuseForcedViews::tree::Node>(u.v_mut()).a1);
          ReuseForcedViews::tree t2 =
              *std::get<ReuseForcedViews::tree::Node>(u.v_mut()).a2;
          if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(t2.v())) {
            if (y < x) {
              return tree::node_crane_reuse(
                  std::move(std::get<ReuseForcedViews::tree::Node>(u.v_mut())
                                .a1),
                  x, tree::node(y, std::move(u1), std::move(t1)), tree::leaf());
            }
            return tree::node_crane_reuse(
                std::move(std::get<ReuseForcedViews::tree::Node>(u.v_mut()).a1),
                y, tree::node(x, std::move(t1), std::move(u1)), tree::leaf());
          }
          return tree::leaf();
        } else {
          if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(u.v())) {
            return tree::leaf();
          } else {
            const auto &[y, u1, t2] =
                std::get<ReuseForcedViews::tree::Node>(u.v());
            if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(t2->v())) {
              if (y < x) {
                return tree::node_crane_reuse(
                    std::move(std::get<ReuseForcedViews::tree::Node>(t.v_mut())
                                  .a1),
                    x,
                    tree::node(std::move(y), crane::child(u1), std::move(t1)),
                    tree::leaf());
              }
              return tree::node_crane_reuse(
                  std::move(std::get<ReuseForcedViews::tree::Node>(t.v_mut())
                                .a1),
                  std::move(y), tree::node(x, std::move(t1), crane::child(u1)),
                  tree::leaf());
            }
            return tree::leaf();
          }
        }
      } else {
        if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(u.v())) {
          return tree::leaf();
        } else {
          const auto &[y, u1, t2] =
              std::get<ReuseForcedViews::tree::Node>(u.v());
          if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(t2->v())) {
            if (y < x) {
              return tree::node_crane_reuse(
                  std::move(std::get<ReuseForcedViews::tree::Node>(t.v_mut())
                                .a1),
                  x, tree::node(std::move(y), crane::child(u1), std::move(t1)),
                  tree::leaf());
            }
            return tree::node_crane_reuse(
                std::move(std::get<ReuseForcedViews::tree::Node>(t.v_mut()).a1),
                std::move(y), tree::node(x, std::move(t1), crane::child(u1)),
                tree::leaf());
          }
          return tree::leaf();
        }
      }
    } else {
      if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(t.v())) {
        return tree::leaf();
      } else {
        const auto &[x, t1, t0] = std::get<ReuseForcedViews::tree::Node>(t.v());
        if (std::holds_alternative<ReuseForcedViews::tree::Node>(t0->v())) {
          return tree::leaf();
        }
        // Reuse the matched cell in place when this is its only owner;
        // otherwise rebuild.
        if (u.v().index() == 1) {
          if (std::get<ReuseForcedViews::tree::Node>(u.v_mut())
                  .a1.use_count() ==
              1) {
            uint64_t y =
                std::move(std::get<ReuseForcedViews::tree::Node>(u.v_mut()).a0);
            ReuseForcedViews::tree u1 = std::move(
                *std::get<ReuseForcedViews::tree::Node>(u.v_mut()).a1);
            ReuseForcedViews::tree t2 =
                *std::get<ReuseForcedViews::tree::Node>(u.v_mut()).a2;
            if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(t2.v())) {
              if (y < x) {
                return tree::node_crane_reuse(
                    std::move(std::get<ReuseForcedViews::tree::Node>(u.v_mut())
                                  .a1),
                    std::move(x),
                    tree::node(y, std::move(u1), crane::child(t1)),
                    tree::leaf());
              }
              return tree::node_crane_reuse(
                  std::move(std::get<ReuseForcedViews::tree::Node>(u.v_mut())
                                .a1),
                  y, tree::node(std::move(x), crane::child(t1), std::move(u1)),
                  tree::leaf());
            }
            return tree::leaf();
          } else {
            if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(u.v())) {
              return tree::leaf();
            } else {
              const auto &[y, u1, t2] =
                  std::get<ReuseForcedViews::tree::Node>(u.v());
              if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(t2->v())) {
                if (y < x) {
                  return tree::node(std::move(x),
                                    tree::node(std::move(y), crane::child(u1),
                                               crane::child(t1)),
                                    tree::leaf());
                }
                return tree::node(std::move(y),
                                  tree::node(std::move(x), crane::child(t1),
                                             crane::child(u1)),
                                  tree::leaf());
              }
              return tree::leaf();
            }
          }
        } else {
          if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(u.v())) {
            return tree::leaf();
          } else {
            const auto &[y, u1, t2] =
                std::get<ReuseForcedViews::tree::Node>(u.v());
            if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(t2->v())) {
              if (y < x) {
                return tree::node(std::move(x),
                                  tree::node(std::move(y), crane::child(u1),
                                             crane::child(t1)),
                                  tree::leaf());
              }
              return tree::node(
                  std::move(y),
                  tree::node(std::move(x), crane::child(t1), crane::child(u1)),
                  tree::leaf());
            }
            return tree::leaf();
          }
        }
      }
    }
  } else {
    if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(t.v())) {
      return tree::leaf();
    } else {
      const auto &[x, t1, t0] = std::get<ReuseForcedViews::tree::Node>(t.v());
      if (std::holds_alternative<ReuseForcedViews::tree::Node>(t0->v())) {
        return tree::leaf();
      }
      // Reuse the matched cell in place when this is its only owner; otherwise
      // rebuild.
      if (u.v().index() == 1) {
        if (std::get<ReuseForcedViews::tree::Node>(u.v_mut()).a1.use_count() ==
            1) {
          uint64_t y =
              std::move(std::get<ReuseForcedViews::tree::Node>(u.v_mut()).a0);
          ReuseForcedViews::tree u1 =
              std::move(*std::get<ReuseForcedViews::tree::Node>(u.v_mut()).a1);
          ReuseForcedViews::tree t2 =
              *std::get<ReuseForcedViews::tree::Node>(u.v_mut()).a2;
          if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(t2.v())) {
            if (y < x) {
              return tree::node_crane_reuse(
                  std::move(std::get<ReuseForcedViews::tree::Node>(u.v_mut())
                                .a1),
                  std::move(x), tree::node(y, std::move(u1), crane::child(t1)),
                  tree::leaf());
            }
            return tree::node_crane_reuse(
                std::move(std::get<ReuseForcedViews::tree::Node>(u.v_mut()).a1),
                y, tree::node(std::move(x), crane::child(t1), std::move(u1)),
                tree::leaf());
          }
          return tree::leaf();
        } else {
          if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(u.v())) {
            return tree::leaf();
          } else {
            const auto &[y, u1, t2] =
                std::get<ReuseForcedViews::tree::Node>(u.v());
            if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(t2->v())) {
              if (y < x) {
                return tree::node(std::move(x),
                                  tree::node(std::move(y), crane::child(u1),
                                             crane::child(t1)),
                                  tree::leaf());
              }
              return tree::node(
                  std::move(y),
                  tree::node(std::move(x), crane::child(t1), crane::child(u1)),
                  tree::leaf());
            }
            return tree::leaf();
          }
        }
      } else {
        if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(u.v())) {
          return tree::leaf();
        } else {
          const auto &[y, u1, t2] =
              std::get<ReuseForcedViews::tree::Node>(u.v());
          if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(t2->v())) {
            if (y < x) {
              return tree::node(
                  std::move(x),
                  tree::node(std::move(y), crane::child(u1), crane::child(t1)),
                  tree::leaf());
            }
            return tree::node(
                std::move(y),
                tree::node(std::move(x), crane::child(t1), crane::child(u1)),
                tree::leaf());
          }
          return tree::leaf();
        }
      }
    }
  }
}

List<ReuseForcedViews::tree>
ReuseForcedViews::carry(List<ReuseForcedViews::tree> q,
                        ReuseForcedViews::tree t) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills. The input's cells are reused in place while uniquely owned.
  crane::rc<List<ReuseForcedViews::tree>> _head{};
  crane::rc<List<ReuseForcedViews::tree>> *_write = &_head;
  crane::rc<List<ReuseForcedViews::tree>> _own =
      crane::rc<List<ReuseForcedViews::tree>>();
  bool _uniq = true;
  ReuseForcedViews::tree cur_t = std::move(t);
  const List<ReuseForcedViews::tree> *cur_q = &q;
  while (true) {
    if (std::holds_alternative<List<ReuseForcedViews::tree>::Nil>(cur_q->v())) {
      if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(cur_t.v())) {
        *_write = crane::make_rc<List<ReuseForcedViews::tree>>(
            List<ReuseForcedViews::tree>::nil());
        break;
      }
      *_write = crane::make_rc<List<ReuseForcedViews::tree>>(
          List<ReuseForcedViews::tree>::cons(
              cur_t, List<ReuseForcedViews::tree>::nil()));
      break;
    } else {
      const auto &[u, q_] =
          std::get<List<ReuseForcedViews::tree>::Cons>(cur_q->v());
      if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(u.v())) {
        *_write = crane::make_rc<List<ReuseForcedViews::tree>>(
            List<ReuseForcedViews::tree>::cons(std::move(cur_t),
                                               crane::child(q_)));
        break;
      }
      if (std::holds_alternative<ReuseForcedViews::tree::Leaf>(cur_t.v())) {
        *_write = crane::make_rc<List<ReuseForcedViews::tree>>(
            List<ReuseForcedViews::tree>::cons(u, crane::child(q_)));
        break;
      }
      auto _read = smash(cur_t, u);
      auto _rs = crane::reuse_step(_own, _uniq, q_);
      *_write = crane::make_rc_reusing_unchecked(
          std::move(_rs.token),
          List<ReuseForcedViews::tree>::Cons(tree::leaf(), nullptr));
      _write =
          &std::get<List<ReuseForcedViews::tree>::Cons>((*_write)->v_mut()).l;
      cur_t = std::move(_read);
      _own = std::move(_rs.next);
      cur_q = _own.get();
    }
  }
  return std::move(*_head);
}

List<std::pair<uint64_t,
               std::pair<std::optional<uint64_t>, std::optional<uint64_t>>>>
ReuseForcedViews::combine(const List<std::pair<uint64_t, uint64_t>> &m,
                          const List<std::pair<uint64_t, uint64_t>> &x) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<std::pair<uint64_t, uint64_t>> *x;
    const List<std::pair<uint64_t, uint64_t>> *m;
  };

  struct _call_combine_aux {
    const List<std::pair<uint64_t, uint64_t>> *m_;
    uint64_t e;
    uint64_t k;
    crane::rc<List<std::pair<uint64_t, uint64_t>>> l;
    List<std::pair<uint64_t, uint64_t>> m;
  };

  struct _after_combine {
    uint64_t k;
    uint64_t e;
  };

  struct _after_combine_in_true {
    uint64_t k;
    uint64_t e;
    uint64_t e_;
  };

  struct _after_combine_aux {
    uint64_t k_;
    uint64_t e_;
  };

  using _frame = std::variant<_call, _call_combine_aux, _after_combine,
                              _after_combine_in_true, _after_combine_aux>;
  List<std::pair<uint64_t,
                 std::pair<std::optional<uint64_t>,
                           std::optional<uint64_t>>>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&x, &m});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<std::pair<uint64_t, uint64_t>> &x =
          *std::get<_call>(_popped).x;
      const List<std::pair<uint64_t, uint64_t>> &m =
          *std::get<_call>(_popped).m;
      _stack.pop_back();
      if (std::holds_alternative<List<std::pair<uint64_t, uint64_t>>::Nil>(
              m.v())) {
        _result = x.template map<
            std::pair<uint64_t, std::pair<std::optional<uint64_t>,
                                          std::optional<uint64_t>>>>([](
            std::pair<uint64_t, uint64_t> p) {
          return std::make_pair(
              p.first, std::make_pair(std::optional<uint64_t>(),
                                      std::make_optional<uint64_t>(p.second)));
        });
      } else {
        const auto &[p, l] =
            std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(m.v());
        const auto &[k, e] = p;
        _stack.emplace_back(_call_combine_aux{&x, e, k, l, m});
      }
    } else if (std::holds_alternative<_call_combine_aux>(_popped)) {
      const List<std::pair<uint64_t, uint64_t>> &m_ =
          *std::get<_call_combine_aux>(_popped).m_;
      auto [_, e, k, l, m] = std::move(std::get<_call_combine_aux>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<std::pair<uint64_t, uint64_t>>::Nil>(
              m_.v())) {
        _result = m.template map<
            std::pair<uint64_t, std::pair<std::optional<uint64_t>,
                                          std::optional<uint64_t>>>>([](
            std::pair<uint64_t, uint64_t> p0) {
          return std::make_pair(
              p0.first, std::make_pair(std::make_optional<uint64_t>(p0.second),
                                       std::optional<uint64_t>()));
        });
      } else {
        const auto &[p0, l_] =
            std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(m_.v());
        const auto &[k_, e_] = p0;
        if (k < k_) {
          _stack.emplace_back(_after_combine{k, e});
          _stack.emplace_back(_call{&m_, crane_raw(l)});
        } else if (k == k_) {
          _stack.emplace_back(_after_combine_in_true{k, e, e_});
          _stack.emplace_back(_call{l_.get(), crane_raw(l)});
        } else {
          _stack.emplace_back(_after_combine_aux{k_, e_});
          _stack.emplace_back(
              _call_combine_aux{l_.get(), e, k, std::move(l), std::move(m)});
        }
      }
    } else if (std::holds_alternative<_after_combine>(_popped)) {
      auto [k, e] = std::move(std::get<_after_combine>(_popped));
      _stack.pop_back();
      _result =
          List<std::pair<uint64_t, std::pair<std::optional<uint64_t>,
                                             std::optional<uint64_t>>>>::cons(
              std::make_pair(k, std::make_pair(std::make_optional<uint64_t>(e),
                                               std::optional<uint64_t>())),
              std::move(_result));
    } else if (std::holds_alternative<_after_combine_in_true>(_popped)) {
      auto [k, e, e_] = std::move(std::get<_after_combine_in_true>(_popped));
      _stack.pop_back();
      _result =
          List<std::pair<uint64_t, std::pair<std::optional<uint64_t>,
                                             std::optional<uint64_t>>>>::cons(
              std::make_pair(k,
                             std::make_pair(std::make_optional<uint64_t>(e),
                                            std::make_optional<uint64_t>(e_))),
              std::move(_result));
    } else {
      auto [k_, e_] = std::move(std::get<_after_combine_aux>(_popped));
      _stack.pop_back();
      _result =
          List<std::pair<uint64_t, std::pair<std::optional<uint64_t>,
                                             std::optional<uint64_t>>>>::cons(
              std::make_pair(k_,
                             std::make_pair(std::optional<uint64_t>(),
                                            std::make_optional<uint64_t>(e_))),
              std::move(_result));
    }
  }
  return _result;
}
