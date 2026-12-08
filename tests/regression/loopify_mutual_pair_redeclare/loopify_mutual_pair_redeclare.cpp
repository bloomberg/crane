#include "loopify_mutual_pair_redeclare.h"

std::pair<uint64_t, uint64_t>
LoopifyMutualPairRedeclare::walk(const LoopifyMutualPairRedeclare::tree &t,
                                 uint64_t s) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t s;
    const LoopifyMutualPairRedeclare::tree *t;
  };

  struct _call_walk_tag_entry {
    uint64_t s0;
    const LoopifyMutualPairRedeclare::tag *g;
  };

  struct _after_first_walk_tag_entry {
    const LoopifyMutualPairRedeclare::tag *g;
  };

  struct _after_second_walk_tag_entry {
    uint64_t x;
  };

  struct _after_first_walk {
    std::shared_ptr<LoopifyMutualPairRedeclare::tree> a;
    const LoopifyMutualPairRedeclare::tree *b;
  };

  struct _after_second_walk {
    uint64_t x;
    List<uint64_t> ys;
  };

  using _frame = std::variant<
      _call, _call_walk_tag_entry, _after_first_walk_tag_entry,
      _after_second_walk_tag_entry, _after_first_walk, _after_second_walk>;
  std::pair<uint64_t, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{s, &t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyMutualPairRedeclare::tree &t = *std::get<_call>(_popped).t;
      auto [s, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMutualPairRedeclare::tree::Leaf>(t.v())) {
        const auto &[n] =
            std::get<LoopifyMutualPairRedeclare::tree::Leaf>(t.v());
        _result = std::make_pair(n, s + 1);
      } else if (
          std::holds_alternative<LoopifyMutualPairRedeclare::tree::Node>(t.v())) {
        const auto &[ts] =
            std::get<LoopifyMutualPairRedeclare::tree::Node>(t.v());
        auto [xs, s1] =
            map_st<LoopifyMutualPairRedeclare::tree, uint64_t>(walk, *ts, s);
        _result = std::make_pair(xs.length(), s1);
      } else {
        const auto &[g] =
            std::get<LoopifyMutualPairRedeclare::tree::Wrap>(t.v());
        _stack.emplace_back(_after_first_walk_tag_entry{g.get()});
        _stack.emplace_back(_call_walk_tag_entry{s, g.get()});
      }
    } else if (std::holds_alternative<_call_walk_tag_entry>(_popped)) {
      const LoopifyMutualPairRedeclare::tag &g =
          *std::get<_call_walk_tag_entry>(_popped).g;
      auto [s0, _] = std::move(std::get<_call_walk_tag_entry>(_popped));
      _stack.pop_back();
      const auto &[a, b] =
          std::get<LoopifyMutualPairRedeclare::tag::Tag0>(g.v());
      _stack.emplace_back(_after_first_walk{a, b.get()});
      _stack.emplace_back(_call{s0, a.get()});
    } else if (std::holds_alternative<_after_first_walk_tag_entry>(_popped)) {
      const LoopifyMutualPairRedeclare::tag &g =
          *std::get<_after_first_walk_tag_entry>(_popped).g;
      _stack.pop_back();
      auto [x, s1] = std::move(_result);
      _stack.emplace_back(_after_second_walk_tag_entry{x});
      _stack.emplace_back(_call_walk_tag_entry{s1, &g});
    } else if (std::holds_alternative<_after_second_walk_tag_entry>(_popped)) {
      auto [x] = std::move(std::get<_after_second_walk_tag_entry>(_popped));
      _stack.pop_back();
      auto [y, s2] = std::move(_result);
      _result = std::make_pair(x + y, s2);
    } else if (std::holds_alternative<_after_first_walk>(_popped)) {
      const LoopifyMutualPairRedeclare::tree &b =
          *std::get<_after_first_walk>(_popped).b;
      auto [a, _] = std::move(std::get<_after_first_walk>(_popped));
      _stack.pop_back();
      auto [x, s1] = std::move(_result);
      std::pair<List<uint64_t>, uint64_t> _tmp4;
      auto map_st0 = [&](const List<LoopifyMutualPairRedeclare::tree> &l,
                         uint64_t s2) -> std::pair<List<uint64_t>, uint64_t> {
        // _stack holds the calls still to run and the work left after each.
        struct _call {
          uint64_t s2;
          const List<LoopifyMutualPairRedeclare::tree> *l;
        };

        struct _after_map_st0 {
          uint64_t y;
        };

        using _frame = std::variant<_call, _after_map_st0>;
        std::pair<List<uint64_t>, uint64_t> _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{s2, &l});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            const List<LoopifyMutualPairRedeclare::tree> &l =
                *std::get<_call>(_popped).l;
            auto [s2, _] = std::move(std::get<_call>(_popped));
            _stack.pop_back();
            if (std::holds_alternative<
                    List<LoopifyMutualPairRedeclare::tree>::Nil>(l.v())) {
              _result = std::make_pair(List<uint64_t>::nil(), s2);
            } else {
              const auto &[x0, xs] =
                  std::get<List<LoopifyMutualPairRedeclare::tree>::Cons>(l.v());
              auto [z, t1] = walk(x0, s2);
              uint64_t y = z + 1;
              _stack.emplace_back(_after_map_st0{y});
              _stack.emplace_back(_call{t1, xs.get()});
            }
          } else {
            auto [y] = std::move(std::get<_after_map_st0>(_popped));
            _stack.pop_back();
            auto [ys, s3] = std::move(_result);
            _result =
                std::make_pair(List<uint64_t>::cons(y, std::move(ys)), s3);
          }
        }
        return _result;
      };
      _tmp4 = map_st0(
          List<LoopifyMutualPairRedeclare::tree>::cons(
              *a, List<LoopifyMutualPairRedeclare::tree>::cons(
                      b, List<LoopifyMutualPairRedeclare::tree>::nil())),
          s1);
      auto [ys, s2] = std::move(_tmp4);
      _stack.emplace_back(_after_second_walk{x, std::move(ys)});
      _stack.emplace_back(_call{s2, &b});
    } else {
      auto [x, ys] = std::move(std::get<_after_second_walk>(_popped));
      _stack.pop_back();
      auto [w, s3] = std::move(_result);
      _result = std::make_pair(x + ys.length() + w, s3);
    }
  }
  return _result;
}

std::pair<uint64_t, uint64_t>
LoopifyMutualPairRedeclare::walk_tag(const LoopifyMutualPairRedeclare::tag &g,
                                     uint64_t s) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t s;
    const LoopifyMutualPairRedeclare::tag *g;
  };

  struct _after_first_walk_tag {
    uint64_t x;
    const LoopifyMutualPairRedeclare::tag *g0;
    List<uint64_t> ys;
  };

  struct _after_second_walk_tag {
    uint64_t x;
    List<uint64_t> ys;
    uint64_t x0;
  };

  using _frame =
      std::variant<_call, _after_first_walk_tag, _after_second_walk_tag>;
  std::pair<uint64_t, uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{s, &g});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyMutualPairRedeclare::tag &g = *std::get<_call>(_popped).g;
      auto [s, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const auto &[a, b] =
          std::get<LoopifyMutualPairRedeclare::tag::Tag0>(g.v());
      auto [x, s1] = [&]() {
        if (std::holds_alternative<LoopifyMutualPairRedeclare::tree::Leaf>(
                a->v())) {
          const auto &[n] =
              std::get<LoopifyMutualPairRedeclare::tree::Leaf>(a->v());
          return std::make_pair(n, s + 1);
        } else if (
            std::holds_alternative<LoopifyMutualPairRedeclare::tree::Node>(
                a->v())) {
          const auto &[ts] =
              std::get<LoopifyMutualPairRedeclare::tree::Node>(a->v());
          auto [xs, s1] =
              map_st<LoopifyMutualPairRedeclare::tree, uint64_t>(walk, *ts, s);
          return std::make_pair(xs.length(), s1);
        } else {
          const auto &[g0] =
              std::get<LoopifyMutualPairRedeclare::tree::Wrap>(a->v());
          auto [x, s1] = walk_tag(*g0, s);
          auto [y, s2] = walk_tag(*g0, s1);
          return std::make_pair(x + y, s2);
        }
      }();
      std::pair<List<uint64_t>, uint64_t> _tmp10;
      auto map_st0 = [&](const List<LoopifyMutualPairRedeclare::tree> &l,
                         uint64_t s0) -> std::pair<List<uint64_t>, uint64_t> {
        // _stack holds the calls still to run and the work left after each.
        struct _call {
          uint64_t s0;
          const List<LoopifyMutualPairRedeclare::tree> *l;
        };

        struct _after_map_st0 {
          uint64_t y;
        };

        using _frame = std::variant<_call, _after_map_st0>;
        std::pair<List<uint64_t>, uint64_t> _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{s0, &l});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            const List<LoopifyMutualPairRedeclare::tree> &l =
                *std::get<_call>(_popped).l;
            auto [s0, _] = std::move(std::get<_call>(_popped));
            _stack.pop_back();
            if (std::holds_alternative<
                    List<LoopifyMutualPairRedeclare::tree>::Nil>(l.v())) {
              _result = std::make_pair(List<uint64_t>::nil(), s0);
            } else {
              const auto &[x0, xs] =
                  std::get<List<LoopifyMutualPairRedeclare::tree>::Cons>(l.v());
              auto [z, t1] = walk(x0, s0);
              uint64_t y = z + 1;
              _stack.emplace_back(_after_map_st0{y});
              _stack.emplace_back(_call{t1, xs.get()});
            }
          } else {
            auto [y] = std::move(std::get<_after_map_st0>(_popped));
            _stack.pop_back();
            auto [ys, s2] = std::move(_result);
            _result =
                std::make_pair(List<uint64_t>::cons(y, std::move(ys)), s2);
          }
        }
        return _result;
      };
      _tmp10 = map_st0(
          List<LoopifyMutualPairRedeclare::tree>::cons(
              *a, List<LoopifyMutualPairRedeclare::tree>::cons(
                      *b, List<LoopifyMutualPairRedeclare::tree>::nil())),
          s1);
      auto [ys, s2] = std::move(_tmp10);
      if (std::holds_alternative<LoopifyMutualPairRedeclare::tree::Leaf>(b->v())) {
        const auto &[n] =
            std::get<LoopifyMutualPairRedeclare::tree::Leaf>(b->v());
        auto [w, s3] = std::make_pair(n, s2 + 1);
        _result = std::make_pair(x + ys.length() + w, s3);
      } else if (std::holds_alternative<LoopifyMutualPairRedeclare::tree::Node>(
                     b->v())) {
        const auto &[ts] =
            std::get<LoopifyMutualPairRedeclare::tree::Node>(b->v());
        auto [xs, s3] =
            map_st<LoopifyMutualPairRedeclare::tree, uint64_t>(walk, *ts, s2);
        auto [w, s4] = std::make_pair(xs.length(), s3);
        _result = std::make_pair(x + ys.length() + w, s4);
      } else {
        const auto &[g0] =
            std::get<LoopifyMutualPairRedeclare::tree::Wrap>(b->v());
        _stack.emplace_back(_after_first_walk_tag{x, g0.get(), std::move(ys)});
        _stack.emplace_back(_call{s2, g0.get()});
      }
    } else if (std::holds_alternative<_after_first_walk_tag>(_popped)) {
      const LoopifyMutualPairRedeclare::tag &g0 =
          *std::get<_after_first_walk_tag>(_popped).g0;
      auto [x, _, ys] = std::move(std::get<_after_first_walk_tag>(_popped));
      _stack.pop_back();
      auto [x0, s3] = std::move(_result);
      _stack.emplace_back(_after_second_walk_tag{x, std::move(ys), x0});
      _stack.emplace_back(_call{s3, &g0});
    } else {
      auto [x, ys, x0] = std::move(std::get<_after_second_walk_tag>(_popped));
      _stack.pop_back();
      auto [y, s4] = std::move(_result);
      auto [w, s5] = std::make_pair(x0 + y, s4);
      _result = std::make_pair(x + ys.length() + w, s5);
    }
  }
  return _result;
}
