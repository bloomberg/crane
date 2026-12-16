#include "binomial_heap.h"

BinomialHeap::tree BinomialHeap::smash(const BinomialHeap::tree &t,
                                       const BinomialHeap::tree &u) {
  if (std::holds_alternative<BinomialHeap::tree::Leaf>(t.v())) {
    return tree::leaf();
  }
  const auto &[x, t1, t0] = std::get<BinomialHeap::tree::Node>(t.v());
  if (std::holds_alternative<BinomialHeap::tree::Node>(t0->v())) {
    return tree::leaf();
  }
  if (std::holds_alternative<BinomialHeap::tree::Leaf>(u.v())) {
    return tree::leaf();
  }
  const auto &[y, u1, t2] = std::get<BinomialHeap::tree::Node>(u.v());
  if (std::holds_alternative<BinomialHeap::tree::Node>(t2->v())) {
    return tree::leaf();
  }
  if (y < x) {
    return tree::node(
        x, tree::node(y, crane::shared_child(u1), crane::shared_child(t1)),
        tree::leaf());
  }
  return tree::node(
      y, tree::node(x, crane::shared_child(t1), crane::shared_child(u1)),
      tree::leaf());
}

List<BinomialHeap::tree> BinomialHeap::carry(const List<BinomialHeap::tree> &q,
                                             const BinomialHeap::tree &t) {
  if (std::holds_alternative<List<BinomialHeap::tree>::Nil>(q.v())) {
    if (std::holds_alternative<BinomialHeap::tree::Node>(t.v())) {
      return List<BinomialHeap::tree>::cons(t, List<BinomialHeap::tree>::nil());
    }
    return List<BinomialHeap::tree>::nil();
  } else {
    const auto &[u, q_] = std::get<List<BinomialHeap::tree>::Cons>(q.v());
    if (std::holds_alternative<BinomialHeap::tree::Leaf>(u.v())) {
      return List<BinomialHeap::tree>::cons(t, crane::shared_child(q_));
    }
    if (std::holds_alternative<BinomialHeap::tree::Node>(t.v())) {
      return List<BinomialHeap::tree>::cons(tree::leaf(),
                                            carry(*q_, smash(t, u)));
    }
    return List<BinomialHeap::tree>::cons(u, crane::shared_child(q_));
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
  }
  const auto &[p1, p_] = std::get<List<BinomialHeap::tree>::Cons>(p.v());
  if (std::holds_alternative<BinomialHeap::tree::Node>(p1.v())) {
    if (std::holds_alternative<List<BinomialHeap::tree>::Nil>(q.v())) {
      return carry(p, c);
    } else {
      const auto &[q1, q_] = std::get<List<BinomialHeap::tree>::Cons>(q.v());
      if (std::holds_alternative<BinomialHeap::tree::Node>(q1.v())) {
        return List<BinomialHeap::tree>::cons(c, join(*p_, *q_, smash(p1, q1)));
      }
      if (std::holds_alternative<BinomialHeap::tree::Node>(c.v())) {
        return List<BinomialHeap::tree>::cons(tree::leaf(),
                                              join(*p_, *q_, smash(c, p1)));
      }
      return List<BinomialHeap::tree>::cons(p1, join(*p_, *q_, tree::leaf()));
    }
  } else {
    if (std::holds_alternative<List<BinomialHeap::tree>::Nil>(q.v())) {
      return carry(p, c);
    } else {
      const auto &[q1, q_] = std::get<List<BinomialHeap::tree>::Cons>(q.v());
      if (std::holds_alternative<BinomialHeap::tree::Leaf>(q1.v())) {
        return List<BinomialHeap::tree>::cons(c, join(*p_, *q_, tree::leaf()));
      }
      if (std::holds_alternative<BinomialHeap::tree::Node>(c.v())) {
        return List<BinomialHeap::tree>::cons(tree::leaf(),
                                              join(*p_, *q_, smash(c, q1)));
      }
      return List<BinomialHeap::tree>::cons(q1, join(*p_, *q_, tree::leaf()));
    }
  }
}

BinomialHeap::priqueue BinomialHeap::unzip(
    const BinomialHeap::tree &t,
    crane::fn<List<BinomialHeap::tree>(List<BinomialHeap::tree>)> cont) {
  if (std::holds_alternative<BinomialHeap::tree::Leaf>(t.v())) {
    return cont(List<BinomialHeap::tree>::nil());
  }
  const auto &[x, t1, t2] = std::get<BinomialHeap::tree::Node>(t.v());
  const BinomialHeap::tree &t1_value = *t1;
  crane::fn<List<BinomialHeap::tree>(List<BinomialHeap::tree>)> f =
      [=, t1_value = t1_value, cont = std::move(cont)](
          const List<BinomialHeap::tree> &q) {
        return List<BinomialHeap::tree>::cons(
            tree::node(x, t1_value, tree::leaf()), cont(q));
      };
  return unzip(*t2, std::move(f));
}

BinomialHeap::priqueue
BinomialHeap::heap_delete_max(const BinomialHeap::tree &t) {
  if (std::holds_alternative<BinomialHeap::tree::Leaf>(t.v())) {
    return List<BinomialHeap::tree>::nil();
  }
  const auto &[_, t1, t0] = std::get<BinomialHeap::tree::Node>(t.v());
  if (std::holds_alternative<BinomialHeap::tree::Node>(t0->v())) {
    return List<BinomialHeap::tree>::nil();
  }
  return unzip(*t1, [](List<BinomialHeap::tree> u) { return u; });
}

BinomialHeap::key
BinomialHeap::find_max_helper(uint64_t current,
                              const List<BinomialHeap::tree> &q) {
  if (std::holds_alternative<List<BinomialHeap::tree>::Nil>(q.v())) {
    return current;
  }
  const auto &[t, q_] = std::get<List<BinomialHeap::tree>::Cons>(q.v());
  if (std::holds_alternative<BinomialHeap::tree::Leaf>(t.v())) {
    return find_max_helper(current, *q_);
  }
  const auto &[x, _, _] = std::get<BinomialHeap::tree::Node>(t.v());
  return find_max_helper(current < x ? x : current, *q_);
}

std::optional<BinomialHeap::key>
BinomialHeap::find_max(const List<BinomialHeap::tree> &q) {
  if (std::holds_alternative<List<BinomialHeap::tree>::Nil>(q.v())) {
    return std::optional<BinomialHeap::key>();
  }
  const auto &[t, q_] = std::get<List<BinomialHeap::tree>::Cons>(q.v());
  if (std::holds_alternative<BinomialHeap::tree::Leaf>(t.v())) {
    return find_max(*q_);
  }
  const auto &[x, _, _] = std::get<BinomialHeap::tree::Node>(t.v());
  return std::make_optional<BinomialHeap::key>(find_max_helper(x, *q_));
}

std::pair<BinomialHeap::priqueue, BinomialHeap::priqueue>
BinomialHeap::delete_max_aux(uint64_t m, const List<BinomialHeap::tree> &p) {
  if (std::holds_alternative<List<BinomialHeap::tree>::Nil>(p.v())) {
    return std::make_pair(List<BinomialHeap::tree>::nil(),
                          List<BinomialHeap::tree>::nil());
  }
  const auto &[t, p_] = std::get<List<BinomialHeap::tree>::Cons>(p.v());
  if (std::holds_alternative<BinomialHeap::tree::Leaf>(t.v())) {
    auto [j, k] = delete_max_aux(m, *p_);
    return std::make_pair(
        List<BinomialHeap::tree>::cons(tree::leaf(), std::move(j)),
        std::move(k));
  } else {
    const auto &[x, t1, t0] = std::get<BinomialHeap::tree::Node>(t.v());
    if (std::holds_alternative<BinomialHeap::tree::Node>(t0->v())) {
      return std::make_pair(List<BinomialHeap::tree>::nil(),
                            List<BinomialHeap::tree>::nil());
    }
    if (x < m) {
      auto [j, k] = delete_max_aux(m, *p_);
      return std::make_pair(
          List<BinomialHeap::tree>::cons(
              tree::node(x, crane::shared_child(t1), tree::leaf()),
              std::move(j)),
          std::move(k));
    } else {
      return std::make_pair(
          List<BinomialHeap::tree>::cons(tree::leaf(), crane::shared_child(p_)),
          heap_delete_max(tree::node(x, crane::shared_child(t1),
                                     tree::leaf())));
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
  }
  const auto &[x, l0] = std::get<List<uint64_t>::Cons>(l.v());
  return insert_list(*l0, insert(x, q));
}

List<uint64_t> BinomialHeap::make_list(uint64_t n, const List<uint64_t> &l) {
  if (n == 0) {
    return List<uint64_t>::cons(0, l);
  }
  uint64_t n0 = n - 1;
  if (n0 == 0) {
    return List<uint64_t>::cons(1, l);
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
