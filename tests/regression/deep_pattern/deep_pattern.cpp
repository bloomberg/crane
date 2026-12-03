#include "deep_pattern.h"

uint64_t
DeepPattern::list_deep_match(const DeepPattern::list<DeepPattern::tree> &l) {
  if (std::holds_alternative<DeepPattern::list<DeepPattern::tree>::Nil>(l.v())) {
    return 0;
  }
  const auto &[t, l0] =
      std::get<DeepPattern::list<DeepPattern::tree>::Cons>(l.v());
  if (std::holds_alternative<DeepPattern::tree::Leaf>(t.v())) {
    const auto &[a] = std::get<DeepPattern::tree::Leaf>(t.v());
    if (std::holds_alternative<DeepPattern::list<DeepPattern::tree>::Nil>(
            l0->v())) {
      return a;
    } else {
      const auto &[t0, l1] =
          std::get<DeepPattern::list<DeepPattern::tree>::Cons>(l0->v());
      if (std::holds_alternative<DeepPattern::tree::Node>(t0.v())) {
        return 0;
      } else {
        const auto &[b] = std::get<DeepPattern::tree::Leaf>(t0.v());
        if (std::holds_alternative<DeepPattern::list<DeepPattern::tree>::Nil>(
                l1->v())) {
          return a + b;
        }
        return 0;
      }
    }
  } else {
    const auto &[t0, t1] = std::get<DeepPattern::tree::Node>(t.v());
    if (std::holds_alternative<DeepPattern::tree::Node>(t0->v())) {
      return 0;
    } else {
      const auto &[a] = std::get<DeepPattern::tree::Leaf>(t0->v());
      if (std::holds_alternative<DeepPattern::tree::Node>(t1->v())) {
        return 0;
      } else {
        const auto &[b] = std::get<DeepPattern::tree::Leaf>(t1->v());
        if (std::holds_alternative<DeepPattern::list<DeepPattern::tree>::Nil>(
                l0->v())) {
          return 0;
        } else {
          const auto &[t2, l1] =
              std::get<DeepPattern::list<DeepPattern::tree>::Cons>(l0->v());
          if (std::holds_alternative<DeepPattern::tree::Leaf>(t2.v())) {
            const auto &[c] = std::get<DeepPattern::tree::Leaf>(t2.v());
            if (std::holds_alternative<
                    DeepPattern::list<DeepPattern::tree>::Nil>(l1->v())) {
              return a + b + c;
            }
            return 0;
          } else {
            const auto &[t3, t4] = std::get<DeepPattern::tree::Node>(t2.v());
            if (std::holds_alternative<DeepPattern::tree::Node>(t3->v())) {
              return 0;
            } else {
              const auto &[c] = std::get<DeepPattern::tree::Leaf>(t3->v());
              if (std::holds_alternative<DeepPattern::tree::Node>(t4->v())) {
                return 0;
              }
              const auto &[d] = std::get<DeepPattern::tree::Leaf>(t4->v());
              if (std::holds_alternative<
                      DeepPattern::list<DeepPattern::tree>::Nil>(l1->v())) {
                return a + b + c + d;
              }
              return 0;
            }
          }
        }
      }
    }
  }
}
