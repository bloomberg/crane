#include "deep_pattern.h"

uint64_t
DeepPattern::list_deep_match(const DeepPattern::list<DeepPattern::tree> &l) {
  if (std::holds_alternative<DeepPattern::list<DeepPattern::tree>::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[t, l0] =
        std::get<DeepPattern::list<DeepPattern::tree>::Cons>(l.v());
    if (std::holds_alternative<DeepPattern::tree::Leaf>(t.v())) {
      const auto &[a] = std::get<DeepPattern::tree::Leaf>(t.v());
      auto &&_sv1 = *l0;
      if (std::holds_alternative<DeepPattern::list<DeepPattern::tree>::Nil>(
              _sv1.v())) {
        return a;
      } else {
        const auto &[t0, l1] =
            std::get<DeepPattern::list<DeepPattern::tree>::Cons>(_sv1.v());
        if (std::holds_alternative<DeepPattern::tree::Leaf>(t0.v())) {
          const auto &[b] = std::get<DeepPattern::tree::Leaf>(t0.v());
          auto &&_sv = *l1;
          if (std::holds_alternative<DeepPattern::list<DeepPattern::tree>::Nil>(
                  _sv.v())) {
            return a + b;
          } else {
            return 0;
          }
        } else {
          return 0;
        }
      }
    } else {
      const auto &[t0, t1] = std::get<DeepPattern::tree::Node>(t.v());
      auto &&_sv1 = *t0;
      if (std::holds_alternative<DeepPattern::tree::Leaf>(_sv1.v())) {
        const auto &[a] = std::get<DeepPattern::tree::Leaf>(_sv1.v());
        auto &&_sv2 = *t1;
        if (std::holds_alternative<DeepPattern::tree::Leaf>(_sv2.v())) {
          const auto &[b] = std::get<DeepPattern::tree::Leaf>(_sv2.v());
          auto &&_sv3 = *l0;
          if (std::holds_alternative<DeepPattern::list<DeepPattern::tree>::Nil>(
                  _sv3.v())) {
            return 0;
          } else {
            const auto &[t2, l1] =
                std::get<DeepPattern::list<DeepPattern::tree>::Cons>(_sv3.v());
            if (std::holds_alternative<DeepPattern::tree::Leaf>(t2.v())) {
              const auto &[c] = std::get<DeepPattern::tree::Leaf>(t2.v());
              auto &&_sv = *l1;
              if (std::holds_alternative<
                      DeepPattern::list<DeepPattern::tree>::Nil>(_sv.v())) {
                return a + b + c;
              } else {
                return 0;
              }
            } else {
              const auto &[t3, t4] = std::get<DeepPattern::tree::Node>(t2.v());
              auto &&_sv5 = *t3;
              if (std::holds_alternative<DeepPattern::tree::Leaf>(_sv5.v())) {
                const auto &[c] = std::get<DeepPattern::tree::Leaf>(_sv5.v());
                auto &&_sv6 = *t4;
                if (std::holds_alternative<DeepPattern::tree::Leaf>(_sv6.v())) {
                  const auto &[d] = std::get<DeepPattern::tree::Leaf>(_sv6.v());
                  auto &&_sv = *l1;
                  if (std::holds_alternative<
                          DeepPattern::list<DeepPattern::tree>::Nil>(_sv.v())) {
                    return a + b + c + d;
                  } else {
                    return 0;
                  }
                } else {
                  return 0;
                }
              } else {
                return 0;
              }
            }
          }
        } else {
          return 0;
        }
      } else {
        return 0;
      }
    }
  }
}
