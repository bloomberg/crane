#include "loopify_list_access.h"

uint64_t LoopifyListAccess::nth(uint64_t n, const List<uint64_t> &l) {
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    if (n == 0) {
      return x;
    }
    cur_l = xs.get();
    n = crane::saturating_sub(n, UINT64_C(1));
  }
  return 0;
}

uint64_t LoopifyListAccess::last(const List<uint64_t> &l) {
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    if (std::holds_alternative<List<uint64_t>::Nil>(xs->v())) {
      return x;
    }
    cur_l = xs.get();
  }
  return 0;
}

uint64_t LoopifyListAccess::index_of_aux(uint64_t x, const List<uint64_t> &l,
                                         uint64_t idx) {
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[y, ys] = *c;
    if (x == y) {
      return idx;
    }
    ++idx;
    cur_l = ys.get();
  }
  return 0;
}

uint64_t LoopifyListAccess::index_of(uint64_t x, const List<uint64_t> &l) {
  return index_of_aux(x, l, 0);
}

bool LoopifyListAccess::member(uint64_t x, const List<uint64_t> &l) {
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[y, ys] = *c;
    if (x == y) {
      return true;
    }
    cur_l = ys.get();
  }
  return false;
}

uint64_t
LoopifyListAccess::lookup(uint64_t key,
                          const List<std::pair<uint64_t, uint64_t>> &l) {
  const List<std::pair<uint64_t, uint64_t>> *cur_l = &l;
  while (const auto *c = std::get_if<List<std::pair<uint64_t, uint64_t>>::Cons>(
             &cur_l->v())) {
    const auto &[p, rest] = *c;
    const auto &[k, v] = p;
    if (k == key) {
      return v;
    }
    cur_l = rest.get();
  }
  return 0;
}

List<uint64_t>
LoopifyListAccess::lookup_all(uint64_t key,
                              const List<std::pair<uint64_t, uint64_t>> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<std::pair<uint64_t, uint64_t>> *cur_l = &l;
  while (const auto *c = std::get_if<List<std::pair<uint64_t, uint64_t>>::Cons>(
             &cur_l->v())) {
    const auto &[p, xs] = *c;
    const auto &[k, v] = p;
    if (k == key) {
      auto _cell = List<uint64_t>::Cons(v, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      continue;
    }
    cur_l = xs.get();
    continue;
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t LoopifyListAccess::count(uint64_t x, const List<uint64_t> &l) {
  std::size_t _pending = 0;
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[y, ys] = *c;
    if (x == y) {
      ++_pending;
    }
    cur_l = ys.get();
  }
  return _pending;
}

bool LoopifyListAccess::elem_at_eq(uint64_t idx, uint64_t val,
                                   const List<uint64_t> &l) {
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    if (idx == 0) {
      return x == val;
    }
    cur_l = xs.get();
    idx = crane::saturating_sub(idx, UINT64_C(1));
  }
  return false;
}

uint64_t LoopifyListAccess::nth_default(uint64_t n, uint64_t default_,
                                        const List<uint64_t> &l) {
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    if (n == 0) {
      return x;
    }
    cur_l = xs.get();
    n = crane::saturating_sub(n, UINT64_C(1));
  }
  return default_;
}
