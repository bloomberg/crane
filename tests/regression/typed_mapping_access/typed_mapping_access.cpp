#include "typed_mapping_access.h"

uint64_t TypedMappingAccess::peek(const access_support::handle &x) {
  return access_support::get(x);
}

access_support::handle TypedMappingAccess::poke(const access_support::handle &x,
                                                uint64_t x0) {
  return access_support::set(x, x0);
}

access_support::handle
TypedMappingAccess::poke_middle(const access_support::handle &h, uint64_t n) {
  return poke(h, n + 1);
}

uint64_t TypedMappingAccess::poke_outer(const access_support::handle &h,
                                        uint64_t n) {
  return access_support::get(poke_middle(h, n + 1));
}

uint64_t TypedMappingAccess::reseat(access_support::handle &h, uint64_t n) {
  return access_support::get(access_support::reseat(h, n));
}

uint64_t TypedMappingAccess::reseat_outer(access_support::handle &h,
                                          uint64_t n) {
  return reseat(h, n) + 1;
}

access_support::handle TypedMappingAccess::keep(access_support::handle x) {
  return access_support::keep(std::move(x));
}

uint64_t TypedMappingAccess::keep_and_reseat(access_support::handle h) {
  access_support::handle k = access_support::keep(h);
  uint64_t r = access_support::get(access_support::reseat(h, UINT64_C(7)));
  return (access_support::get(k)) + r;
}

uint64_t TypedMappingAccess::buf_size(const access_support::buf &x) {
  return access_support::buf_len(x);
}

access_support::buf TypedMappingAccess::push(access_support::buf &x,
                                             uint64_t x0) {
  return access_support::buf_push(x, x0);
}

access_support::buf TypedMappingAccess::push_middle(access_support::buf &b) {
  return push(b, 1);
}

uint64_t TypedMappingAccess::push_outer(access_support::buf &b) {
  return access_support::buf_len(push_middle(b));
}

uint64_t TypedMappingAccess::pong(access_support::handle &h, uint64_t n) {
  // Tail recursion as a loop.
  while (n != 0) {
    uint64_t m = n - 1;
    if (m == 0) {
      return access_support::get(access_support::reseat(h, UINT64_C(9)));
    }
    uint64_t m0 = m - 1;
    n = m0;
  }
  return access_support::get(h);
}

uint64_t TypedMappingAccess::ping(access_support::handle &h, uint64_t n) {
  // Tail recursion as a loop.
  while (n != 0) {
    uint64_t m = n - 1;
    if (m == 0) {
      return access_support::get(h);
    }
    uint64_t m0 = m - 1;
    n = m0;
  }
  return access_support::get(access_support::reseat(h, UINT64_C(9)));
}

uint64_t TypedMappingAccess::reseat_value(access_support::handle h) {
  return access_support::get(access_support::reseat(h, UINT64_C(3)));
}

uint64_t TypedMappingAccess::through_value(const access_support::handle &h) {
  return apply_handle(reseat_value, h);
}

uint64_t TypedMappingAccess::reseat_fresh(uint64_t n) {
  return reseat(crane::writable(access_support::make(n)).ref(), 4);
}

uint64_t TypedMappingAccess::reseat_fresh_op(uint64_t n) {
  return access_support::get(access_support::reseat(
      crane::writable(access_support::make(n)).ref(), UINT64_C(2)));
}

uint64_t TypedMappingAccess::push_fresh(uint64_t n) {
  return push_outer(crane::writable(access_support::buf_make(n)).ref());
}

uint64_t TypedMappingAccess::reseat_loop(access_support::handle &h,
                                         uint64_t n) {
  // Tail recursion as a loop.
  access_support::handle &cur_h = h;
  while (n != 0) {
    uint64_t m = n - 1;
    cur_h = access_support::reseat(cur_h, n);
    n = m;
  }
  return access_support::get(cur_h);
}

uint64_t TypedMappingAccess::push_loop(access_support::buf &b, uint64_t n) {
  // Tail recursion as a loop.
  access_support::buf &cur_b = b;
  while (n != 0) {
    uint64_t m = n - 1;
    cur_b = access_support::buf_push(cur_b, n);
    n = m;
  }
  return access_support::buf_len(cur_b);
}

uint64_t TypedMappingAccess::reseat_sum(access_support::handle &h, uint64_t n) {
  // Explicit stack for the non-tail recursion of reseat_sum.
  struct _call {
    uint64_t n;
  };

  struct _after_reseat_sum {
    uint64_t n;
  };

  using _frame = std::variant<_call, _after_reseat_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = access_support::get(h);
      } else {
        uint64_t m = n - 1;
        _stack.emplace_back(_after_reseat_sum{n});
        _stack.emplace_back(_call{m});
      }
    } else {
      auto [n] = std::move(std::get<_after_reseat_sum>(_popped));
      _stack.pop_back();
      auto _once1 = access_support::get(access_support::reseat(h, n));
      auto _once2 = _result;
      _result = _once1 + std::move(_once2);
    }
  }
  return _result;
}

uint64_t TypedMappingAccess::reseat_each(access_support::handle &h,
                                         const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  access_support::handle &cur_h = h;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return access_support::get(cur_h);
    } else {
      const auto &[x, r] = std::get<List<uint64_t>::Cons>(cur_l->v());
      cur_l = r.get();
      cur_h = access_support::reseat(cur_h, x);
    }
  }
}

uint64_t TypedMappingAccess::push_each(access_support::buf &b,
                                       const List<uint64_t> &l) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  access_support::buf &cur_b = b;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return access_support::buf_len(cur_b);
    } else {
      const auto &[x, r] = std::get<List<uint64_t>::Cons>(cur_l->v());
      cur_l = r.get();
      cur_b = access_support::buf_push(cur_b, x);
    }
  }
}

List<uint64_t> TypedMappingAccess::push_all(access_support::buf &b,
                                            const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, r] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto _cell = List<uint64_t>::Cons(
          access_support::buf_len(access_support::buf_push(b, x)), nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = r.get();
      continue;
    }
  }
  return std::move(*_root);
}

uint64_t TypedMappingAccess::reseat_down(access_support::handle &h,
                                         const List<uint64_t> &l) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  const List<uint64_t> *cur_l = &l;
  access_support::handle &cur_h = h;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      uint64_t _result = access_support::get(cur_h);
      while (_pending != 0) {
        ++_result;
        --_pending;
      }
      return _result;
    } else {
      const auto &[x, r] = std::get<List<uint64_t>::Cons>(cur_l->v());
      ++_pending;
      cur_l = r.get();
      cur_h = access_support::reseat(cur_h, x);
    }
  }
}

List<uint64_t>
TypedMappingAccess::reseat_each_value(const List<access_support::handle> &l) {
  return l.template map<uint64_t>([](const access_support::handle &h) {
    return access_support::get(
        access_support::reseat(crane::writable(h).ref(), UINT64_C(1)));
  });
}

List<uint64_t>
TypedMappingAccess::reseat_captured(const access_support::handle &h,
                                    const List<uint64_t> &l) {
  return l.template map<uint64_t>([=](uint64_t x) {
    return access_support::get(
        access_support::reseat(crane::writable(h).ref(), x));
  });
}
