#include "loopify_mutual_frame_untyped_binder.h"

uint64_t LoopifyMutualFrameUntypedBinder::tree_obs(
    const LoopifyMutualFrameUntypedBinder::tree &t) {
  // Explicit stack for the non-tail recursion of tree_obs.
  struct _call {
    const LoopifyMutualFrameUntypedBinder::tree *t;
  };

  struct _after_first_tree_obs {
    uint64_t v;
    const LoopifyMutualFrameUntypedBinder::tree *r;
  };

  struct _after_second_tree_obs {
    uint64_t v;
    uint64_t tree_obs_l;
  };

  using _frame =
      std::variant<_call, _after_first_tree_obs, _after_second_tree_obs>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyMutualFrameUntypedBinder::tree &t = *t_ptr;
      if (std::holds_alternative<LoopifyMutualFrameUntypedBinder::tree::Leaf>(
              t.v())) {
        _result = 1;
      } else {
        const auto &[l, v, r] =
            std::get<LoopifyMutualFrameUntypedBinder::tree::Node>(t.v());
        _stack.emplace_back(_after_first_tree_obs{v, r.get()});
        _stack.emplace_back(_call{l.get()});
      }
    } else if (std::holds_alternative<_after_first_tree_obs>(_popped)) {
      auto [v, r_ptr] = std::move(std::get<_after_first_tree_obs>(_popped));
      _stack.pop_back();
      const LoopifyMutualFrameUntypedBinder::tree &r = *r_ptr;
      _stack.emplace_back(_after_second_tree_obs{v, _result});
      _stack.emplace_back(_call{&r});
    } else {
      auto [v, tree_obs_l] =
          std::move(std::get<_after_second_tree_obs>(_popped));
      _stack.pop_back();
      auto _once1 = tree_obs_l * UINT64_C(7) + v + _result * 3;
      _result = _once1 % UINT64_C(10007);
    }
  }
  return _result;
}

std::optional<Sum<uint64_t, String>>
LoopifyMutualFrameUntypedBinder::h1a(uint64_t,
                                     const std::pair<List<String>, bool> &) {
  return std::optional<Sum<uint64_t, String>>();
}

uint64_t
LoopifyMutualFrameUntypedBinder::h1b(uint64_t n12,
                                     const List<std::optional<uint64_t>> &) {
  if (n12 == 0) {
    return std::sub_sat(
        UINT64_C(260),
        tree_obs(tree::node(tree::leaf(), UINT64_C(12), tree::leaf())));
  }
  uint64_t m15 = n12 - 1;
  auto _once1 = [&]() {
    auto go16 = [&](const List<bool> &l17, uint64_t) -> uint64_t {
      // Explicit stack for the non-tail recursion of go16.
      struct _call {
        const List<bool> *l17;
      };

      struct _after_go16 {};

      using _frame = std::variant<_call, _after_go16>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{&l17});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [l17_ptr] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const List<bool> &l17 = *l17_ptr;
          if (std::holds_alternative<List<bool>::Nil>(l17.v())) {
            _result =
                tree_obs(tree::node(tree::leaf(), UINT64_C(11), tree::leaf()));
          } else {
            const auto &[_, rest20] = std::get<List<bool>::Cons>(l17.v());
            _stack.emplace_back(_after_go16{});
            _stack.emplace_back(_call{rest20.get()});
          }
        } else {
          _stack.pop_back();
          uint64_t rv21 = _result;
          auto go22 = [&](const List<String> &l23, uint64_t) -> uint64_t {
            // Tail recursion as a loop.
            const List<String> *cur_l23 = &l23;
            while (true) {
              if (std::holds_alternative<List<String>::Nil>(cur_l23->v())) {
                return rv21;
              } else {
                const auto &[_, rest26] =
                    std::get<List<String>::Cons>(cur_l23->v());
                cur_l23 = rest26.get();
              }
            }
          };
          _result = go22(
              List<String>::cons(
                  String::emptystring(),
                  List<String>::cons(
                      String::string0(
                          Ascii::ascii0(false, false, false, true, false, true,
                                        true, false),
                          String::string0(
                              Ascii::ascii0(true, false, true, false, false,
                                            true, true, false),
                              String::string0(
                                  Ascii::ascii0(false, false, true, true, false,
                                                true, true, false),
                                  String::string0(
                                      Ascii::ascii0(false, false, true, true,
                                                    false, true, true, false),
                                      String::string0(
                                          Ascii::ascii0(true, true, true, true,
                                                        false, true, true,
                                                        false),
                                          String::emptystring()))))),
                      List<String>::nil())),
              UINT64_C(11));
        }
      }
      return _result;
    };
    return go16(
        mon_list<bool>::mop(
            List<bool>::cons(
                true, List<bool>::cons(
                          true, List<bool>::cons(false, List<bool>::nil()))),
            List<bool>::cons(false, List<bool>::cons(true, List<bool>::nil()))),
        n12);
  }();
  return m15 != 0 ? _once1 % m15 : _once1;
}
