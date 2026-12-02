#include "captured_record_copied_per_event.h"

CapturedRecordCopiedPerEvent::leaf
CapturedRecordCopiedPerEvent::lf(const Nat &n) {
  return leaf{List<Nat>::cons(n, List<Nat>::nil()),
              List<Nat>::cons(n, List<Nat>::nil()),
              List<Nat>::cons(n, List<Nat>::nil()),
              List<Nat>::cons(n, List<Nat>::nil())};
}

CapturedRecordCopiedPerEvent::mid
CapturedRecordCopiedPerEvent::md(const Nat &n) {
  return mid{lf(n), lf(n), lf(n), lf(n)};
}

CapturedRecordCopiedPerEvent::blk
CapturedRecordCopiedPerEvent::mk(const Nat &n) {
  return blk{md(n), md(n), md(n), md(n), n};
}

Itree<CapturedRecordCopiedPerEvent::TickE, std::monostate>
CapturedRecordCopiedPerEvent::ticks(const Nat &k) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto resum_id = crane::immortal(
      CategoryOps::ReSum_id<crane::obj, crane::fn<crane::obj(crane::obj)>>(
          [](crane::obj) {
            return crane_erase_global<Function::Id_IFun, crane::obj>();
          },
          crane::obj()));
  if (std::holds_alternative<Nat::O>(k.v())) {
    return Itree<CapturedRecordCopiedPerEvent::TickE, std::monostate>::go(
        ItreeF<CapturedRecordCopiedPerEvent::TickE, std::monostate,
               Itree<CapturedRecordCopiedPerEvent::TickE,
                     std::monostate>>::retf(std::monostate{}));
  } else {
    const auto &[k_] = std::get<Nat::S>(k.v());
    const Nat &k_value_ = *k_;
    return ITree::bind<CapturedRecordCopiedPerEvent::TickE, std::monostate,
                       std::monostate>(
        ITree::trigger<CapturedRecordCopiedPerEvent::TickE, std::monostate>(
            Subevent::subevent<CapturedRecordCopiedPerEvent::TickE,
                               CapturedRecordCopiedPerEvent::TickE,
                               std::monostate>(resum_id, TickE::TICK)),
        [=, k_value_ = k_value_](std::monostate) { return ticks(k_value_); });
  }
}

Itree<CapturedRecordCopiedPerEvent::TickE, Nat>
CapturedRecordCopiedPerEvent::step(const CapturedRecordCopiedPerEvent::blk &b,
                                   const Nat &k) {
  const auto &b_tag = b.tag;
  return ITree::bind<CapturedRecordCopiedPerEvent::TickE, std::monostate, Nat>(
      ticks(k), [=](std::monostate) {
        return Itree<CapturedRecordCopiedPerEvent::TickE, Nat>::go(ItreeF<
            CapturedRecordCopiedPerEvent::TickE, Nat,
            Itree<CapturedRecordCopiedPerEvent::TickE, Nat>>::retf(b_tag));
      });
}

Itree<CapturedRecordCopiedPerEvent::TickE, Nat>
CapturedRecordCopiedPerEvent::steps(const Nat &n, const Nat &k,
                                    const CapturedRecordCopiedPerEvent::blk &b,
                                    const Nat &acc) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    return Itree<CapturedRecordCopiedPerEvent::TickE, Nat>::go(
        ItreeF<CapturedRecordCopiedPerEvent::TickE, Nat,
               Itree<CapturedRecordCopiedPerEvent::TickE, Nat>>::retf(acc));
  } else {
    const auto &[n_] = std::get<Nat::S>(n.v());
    const Nat &n_value_ = *n_;
    return ITree::bind<CapturedRecordCopiedPerEvent::TickE, Nat, Nat>(
        step(b, k), [=, acc = acc, b = b, k = k, n_value_ = n_value_](Nat x) {
          return steps(n_value_, k, b, acc.add(std::move(x)));
        });
  }
}

std::optional<Nat> CapturedRecordCopiedPerEvent::run(
    const Nat &fuel, const Itree<CapturedRecordCopiedPerEvent::TickE, Nat> &t) {
  if (std::holds_alternative<Nat::O>(fuel.v())) {
    return std::optional<Nat>();
  } else {
    const auto &[f] = std::get<Nat::S>(fuel.v());
    auto &&_sv0 = t.observe();
    if (std::holds_alternative<
            ItreeF<CapturedRecordCopiedPerEvent::TickE, Nat,
                   Itree<CapturedRecordCopiedPerEvent::TickE, Nat>>::RetF>(
            _sv0.v())) {
      const auto &[r] = std::get<
          ItreeF<CapturedRecordCopiedPerEvent::TickE, Nat,
                 Itree<CapturedRecordCopiedPerEvent::TickE, Nat>>::RetF>(
          _sv0.v());
      return std::make_optional<Nat>(r);
    } else if (std::holds_alternative<ItreeF<
                   CapturedRecordCopiedPerEvent::TickE, Nat,
                   Itree<CapturedRecordCopiedPerEvent::TickE, Nat>>::TauF>(
                   _sv0.v())) {
      const auto &[t_] = std::get<
          ItreeF<CapturedRecordCopiedPerEvent::TickE, Nat,
                 Itree<CapturedRecordCopiedPerEvent::TickE, Nat>>::TauF>(
          _sv0.v());
      return run(*f, t_);
    } else {
      const auto &[_, k] = std::get<
          ItreeF<CapturedRecordCopiedPerEvent::TickE, Nat,
                 Itree<CapturedRecordCopiedPerEvent::TickE, Nat>>::VisF>(
          _sv0.v());
      return run(*f, k(std::monostate{}));
    }
  }
}

crane::obj Function::Id_IFun(crane::obj e) { return e; }
