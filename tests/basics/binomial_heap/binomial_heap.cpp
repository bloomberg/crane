#include "binomial_heap.h"

BinomialHeap::tree BinomialHeap::smash(const BinomialHeap::tree &t,
                                       const BinomialHeap::tree &u) {
  if (std::holds_alternative<BinomialHeap::tree::Node>(t.v())) {
    const auto &[x, t1, t0] = std::get<BinomialHeap::tree::Node>(t.v());
    auto &&_sv = *t0;
    if (std::holds_alternative<BinomialHeap::tree::Node>(_sv.v())) {
      return tree::leaf();
    } else {
      if (std::holds_alternative<BinomialHeap::tree::Node>(u.v())) {
        const auto &[y, u1, t2] = std::get<BinomialHeap::tree::Node>(u.v());
        auto &&_sv = *t2;
        if (std::holds_alternative<BinomialHeap::tree::Node>(_sv.v())) {
          return tree::leaf();
        } else {
          if (y < x) {
            return tree::node(x, tree::node(y, crane::shared_child(u1),
                                            crane::shared_child(t1)),
                              tree::leaf());
          }
          return tree::node(y, tree::node(x, crane::shared_child(t1),
                                          crane::shared_child(u1)),
                            tree::leaf());
        }
      } else {
        return tree::leaf();
      }
    }
  } else {
    return tree::leaf();
  }
}

List<BinomialHeap::tree> BinomialHeap::carry(const List<BinomialHeap::tree> &q,
                                             const BinomialHeap::tree &t) {
  if (std::holds_alternative<List<BinomialHeap::tree>::Nil>(q.v())) {
    if (std::holds_alternative<BinomialHeap::tree::Node>(t.v())) {
      return List<BinomialHeap::tree>::cons(t, List<BinomialHeap::tree>::nil());
    } else {
      return List<BinomialHeap::tree>::nil();
    }
  } else {
    const auto &[u, q_] = std::get<List<BinomialHeap::tree>::Cons>(q.v());
    if (std::holds_alternative<BinomialHeap::tree::Node>(u.v())) {
      if (std::holds_alternative<BinomialHeap::tree::Node>(t.v())) {
        return List<BinomialHeap::tree>::cons(tree::leaf(),
                                              carry(*q_, smash(t, u)));
      } else {
        return List<BinomialHeap::tree>::cons(u, crane::shared_child(q_));
      }
    } else {
      return List<BinomialHeap::tree>::cons(t, crane::shared_child(q_));
    }
  }
}

BinomialHeap::priqueue BinomialHeap::insert(uint64_t x,
                                            const List<BinomialHeap::tree> &q) {
  return carry(q, tree::node(x, tree::leaf(), tree::leaf()));
}

BinomialHeap::priqueue BinomialHeap::join(const List<BinomialHeap::tree> &p,
                                          const List<BinomialHeap::tree> &q,
                                          const BinomialHeap::tree &c) {
  if (std::holds_alternative<List<BinomialHeap::tree>::Nil>(p.v())) {
    return carry(q, c);
  } else {
    const auto &[p1, p_] = std::get<List<BinomialHeap::tree>::Cons>(p.v());
    if (std::holds_alternative<BinomialHeap::tree::Node>(p1.v())) {
      if (std::holds_alternative<List<BinomialHeap::tree>::Nil>(q.v())) {
        return carry(p, c);
      } else {
        const auto &[q1, q_] = std::get<List<BinomialHeap::tree>::Cons>(q.v());
        if (std::holds_alternative<BinomialHeap::tree::Node>(q1.v())) {
          return List<BinomialHeap::tree>::cons(c,
                                                join(*p_, *q_, smash(p1, q1)));
        } else {
          if (std::holds_alternative<BinomialHeap::tree::Node>(c.v())) {
            return List<BinomialHeap::tree>::cons(tree::leaf(),
                                                  join(*p_, *q_, smash(c, p1)));
          } else {
            return List<BinomialHeap::tree>::cons(p1,
                                                  join(*p_, *q_, tree::leaf()));
          }
        }
      }
    } else {
      if (std::holds_alternative<List<BinomialHeap::tree>::Nil>(q.v())) {
        return carry(p, c);
      } else {
        const auto &[q1, q_] = std::get<List<BinomialHeap::tree>::Cons>(q.v());
        if (std::holds_alternative<BinomialHeap::tree::Node>(q1.v())) {
          if (std::holds_alternative<BinomialHeap::tree::Node>(c.v())) {
            return List<BinomialHeap::tree>::cons(tree::leaf(),
                                                  join(*p_, *q_, smash(c, q1)));
          } else {
            return List<BinomialHeap::tree>::cons(q1,
                                                  join(*p_, *q_, tree::leaf()));
          }
        } else {
          return List<BinomialHeap::tree>::cons(c,
                                                join(*p_, *q_, tree::leaf()));
        }
      }
    }
  }
}

BinomialHeap::priqueue BinomialHeap::unzip(
    const BinomialHeap::tree &t,
    crane::fn<List<BinomialHeap::tree>(List<BinomialHeap::tree>)> cont) {
  if (std::holds_alternative<BinomialHeap::tree::Node>(t.v())) {
    const auto &[x, t1, t2] = std::get<BinomialHeap::tree::Node>(t.v());
    const BinomialHeap::tree &t1_value = *t1;
    const BinomialHeap::tree &t2_value = *t2;
    crane::fn<List<BinomialHeap::tree>(BinomialHeap::priqueue)> f =
        [=, t1_value = t1_value, cont = std::move(cont)](
            const BinomialHeap::priqueue &q) {
          return List<BinomialHeap::tree>::cons(
              tree::node(x, t1_value, tree::leaf()), cont(q));
        };
    return unzip(t2_value, std::move(f));
  } else {
    return cont(List<BinomialHeap::tree>::nil());
  }
}

BinomialHeap::priqueue
BinomialHeap::heap_delete_max(const BinomialHeap::tree &t) {
  if (std::holds_alternative<BinomialHeap::tree::Node>(t.v())) {
    const auto &[_, t1, t0] = std::get<BinomialHeap::tree::Node>(t.v());
    const BinomialHeap::tree &t1_value = *t1;
    const BinomialHeap::tree &t0_value = *t0;
    if (std::holds_alternative<BinomialHeap::tree::Node>(t0_value.v())) {
      return List<BinomialHeap::tree>::nil();
    } else {
      return unzip(t1_value, [](List<BinomialHeap::tree> u) { return u; });
    }
  } else {
    return List<BinomialHeap::tree>::nil();
  }
}

BinomialHeap::key
BinomialHeap::find_max_helper(uint64_t current,
                              const List<BinomialHeap::tree> &q) {
  if (std::holds_alternative<List<BinomialHeap::tree>::Nil>(q.v())) {
    return current;
  } else {
    const auto &[t, q_] = std::get<List<BinomialHeap::tree>::Cons>(q.v());
    if (std::holds_alternative<BinomialHeap::tree::Node>(t.v())) {
      const auto &[x, _, _] = std::get<BinomialHeap::tree::Node>(t.v());
      return find_max_helper(current < x ? x : current, *q_);
    } else {
      return find_max_helper(current, *q_);
    }
  }
}

std::optional<BinomialHeap::key>
BinomialHeap::find_max(const List<BinomialHeap::tree> &q) {
  if (std::holds_alternative<List<BinomialHeap::tree>::Nil>(q.v())) {
    return std::optional<BinomialHeap::key>();
  } else {
    const auto &[t, q_] = std::get<List<BinomialHeap::tree>::Cons>(q.v());
    if (std::holds_alternative<BinomialHeap::tree::Node>(t.v())) {
      const auto &[x, _, _] = std::get<BinomialHeap::tree::Node>(t.v());
      return std::make_optional<BinomialHeap::key>(find_max_helper(x, *q_));
    } else {
      return find_max(*q_);
    }
  }
}

std::pair<BinomialHeap::priqueue, BinomialHeap::priqueue>
BinomialHeap::delete_max_aux(uint64_t m, const List<BinomialHeap::tree> &p) {
  if (std::holds_alternative<List<BinomialHeap::tree>::Nil>(p.v())) {
    return std::make_pair(List<BinomialHeap::tree>::nil(),
                          List<BinomialHeap::tree>::nil());
  } else {
    const auto &[t, p_] = std::get<List<BinomialHeap::tree>::Cons>(p.v());
    if (std::holds_alternative<BinomialHeap::tree::Node>(t.v())) {
      const auto &[x, t1, t0] = std::get<BinomialHeap::tree::Node>(t.v());
      auto &&_sv = *t0;
      if (std::holds_alternative<BinomialHeap::tree::Node>(_sv.v())) {
        return std::make_pair(List<BinomialHeap::tree>::nil(),
                              List<BinomialHeap::tree>::nil());
      } else {
        if (x < m) {
          auto [j, k] = delete_max_aux(m, *p_);
          return std::make_pair(
              List<BinomialHeap::tree>::cons(
                  tree::node(x, crane::shared_child(t1), tree::leaf()),
                  std::move(j)),
              std::move(k));
        } else {
          return std::make_pair(
              List<BinomialHeap::tree>::cons(tree::leaf(),
                                             crane::shared_child(p_)),
              heap_delete_max(
                  tree::node(x, crane::shared_child(t1), tree::leaf())));
        }
      }
    } else {
      auto [j, k] = delete_max_aux(m, *p_);
      return std::make_pair(
          List<BinomialHeap::tree>::cons(tree::leaf(), std::move(j)),
          std::move(k));
    }
  }
}

std::optional<std::pair<BinomialHeap::key, BinomialHeap::priqueue>>
BinomialHeap::delete_max(const List<BinomialHeap::tree> &q) {
  auto _cs = find_max(q);
  if (_cs.has_value()) {
    const uint64_t &m = *_cs;
    auto [p_, q_] = delete_max_aux(m, q);
    return std::make_optional<
        std::pair<BinomialHeap::key, BinomialHeap::priqueue>>(
        std::make_pair(m, join(p_, q_, tree::leaf())));
  } else {
    return std::optional<std::pair<BinomialHeap::key,
                                   BinomialHeap::priqueue>>();
  }
}

BinomialHeap::priqueue BinomialHeap::merge(const List<BinomialHeap::tree> &p,
                                           const List<BinomialHeap::tree> &q) {
  return join(p, q, tree::leaf());
}

BinomialHeap::priqueue BinomialHeap::insert_list(const List<uint64_t> &l,
                                                 List<BinomialHeap::tree> q) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return q;
  } else {
    const auto &[x, l0] = std::get<List<uint64_t>::Cons>(l.v());
    return insert_list(*l0, insert(x, q));
  }
}

List<uint64_t> BinomialHeap::make_list(uint64_t n, const List<uint64_t> &l) {
  if (n == 0) {
    return List<uint64_t>::cons(UINT64_C(0), l);
  }
  uint64_t n0 = n - 1;
  if (n0 == 0) {
    return List<uint64_t>::cons(UINT64_C(1), l);
  }
  uint64_t n1 = n0 - 1;
  return make_list(n1, List<uint64_t>::cons(n1 + 1 + 1, l));
}

BinomialHeap::key BinomialHeap::help(const List<BinomialHeap::tree> &c) {
  auto _cs = delete_max(c);
  if (_cs.has_value()) {
    const std::pair<uint64_t, List<BinomialHeap::tree>> &p = *_cs;
    const auto &[k, _] = p;
    return k;
  } else {
    return UINT64_C(0);
  }
}
