#include "loopify_option_maybe.h"

std::optional<uint64_t> LoopifyOptionMaybe::find_even(const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return std::optional<uint64_t>();
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (x % 2 == 0) {
        return std::make_optional<uint64_t>(x);
      }
      cur_l = xs.get();
    }
  }
}

std::optional<uint64_t>
LoopifyOptionMaybe::find_greater(uint64_t threshold, const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return std::optional<uint64_t>();
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (threshold < x) {
        return std::make_optional<uint64_t>(x);
      }
      cur_l = xs.get();
    }
  }
}

std::optional<uint64_t>
LoopifyOptionMaybe::lookup(uint64_t key,
                           const List<std::pair<uint64_t, uint64_t>> &l) {
  // Tail recursion as a loop.
  const List<std::pair<uint64_t, uint64_t>> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<std::pair<uint64_t, uint64_t>>::Nil>(
            cur_l->v())) {
      return std::optional<uint64_t>();
    } else {
      const auto &[p, xs] =
          std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(cur_l->v());
      const auto &[k, v] = p;
      if (key == k) {
        return std::make_optional<uint64_t>(v);
      }
      cur_l = xs.get();
    }
  }
}

List<uint64_t>
LoopifyOptionMaybe::lookup_all(uint64_t key,
                               const List<std::pair<uint64_t, uint64_t>> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<std::pair<uint64_t, uint64_t>> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<std::pair<uint64_t, uint64_t>>::Nil>(
            cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[p, xs] =
          std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(cur_l->v());
      const auto &[k, v] = p;
      if (key == k) {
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
  }
  return std::move(*_root);
}

std::optional<uint64_t> LoopifyOptionMaybe::safe_head(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return std::optional<uint64_t>();
  } else {
    const auto &[x, _] = std::get<List<uint64_t>::Cons>(l.v());
    return std::make_optional<uint64_t>(x);
  }
}

std::optional<List<uint64_t>>
LoopifyOptionMaybe::safe_tail(const List<uint64_t> &l) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return std::optional<List<uint64_t>>();
  } else {
    const auto &[_, xs] = std::get<List<uint64_t>::Cons>(l.v());
    return std::make_optional<List<uint64_t>>(*xs);
  }
}

List<uint64_t>
LoopifyOptionMaybe::catMaybes(const List<std::optional<uint64_t>> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<std::optional<uint64_t>> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<std::optional<uint64_t>>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[o, xs] =
          std::get<List<std::optional<uint64_t>>::Cons>(cur_l->v());
      if (o.has_value()) {
        const uint64_t &x = *o;
        auto _cell = List<uint64_t>::Cons(x, nullptr);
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
  }
  return std::move(*_root);
}

std::optional<uint64_t>
LoopifyOptionMaybe::find_index_even_aux(const List<uint64_t> &l, uint64_t idx) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return std::optional<uint64_t>();
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (x % 2 == 0) {
        return std::make_optional<uint64_t>(idx);
      }
      ++idx;
      cur_l = xs.get();
    }
  }
}

std::optional<uint64_t>
LoopifyOptionMaybe::find_index_even(const List<uint64_t> &l) {
  return find_index_even_aux(l, 0);
}
