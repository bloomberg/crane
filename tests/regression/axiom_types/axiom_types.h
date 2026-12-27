#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct AxiomTypes {
  using MysteryType = crane::obj /* AXIOM TO BE REALIZED */;
  static MysteryType mystery_value();
  static MysteryType mystery_function(MysteryType x);
  static MysteryType use_axiom();

  struct AxiomRecord {
    uint64_t normal_field;
    MysteryType axiom_field;
  };

  static AxiomRecord make_axiom_record();
  static MysteryType extract_axiom_field(const AxiomRecord &r);

  struct AxiomInductive {
    // TYPES
    struct AxConstr1 {
      uint64_t a0;
    };

    struct AxConstr2 {
      MysteryType a0;
    };

    using variant_t = std::variant<AxConstr1, AxConstr2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    AxiomInductive() {}

    explicit AxiomInductive(AxConstr1 _v) : v_(std::move(_v)) {}

    explicit AxiomInductive(AxConstr2 _v) : v_(std::move(_v)) {}

    static AxiomInductive axconstr1(uint64_t a0) {
      return AxiomInductive(AxConstr1{a0});
    }

    static AxiomInductive axconstr2(MysteryType a0) {
      return AxiomInductive(AxConstr2{std::move(a0)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P AxiomInductive_rect(F &&axConstr1, G &&axConstr2,
                               const AxiomInductive &a) {
    if (std::holds_alternative<AxiomInductive::AxConstr1>(a.v())) {
      const auto &[n] = std::get<AxiomInductive::AxConstr1>(a.v());
      return axConstr1(n);
    } else {
      const auto &[m] = std::get<AxiomInductive::AxConstr2>(a.v());
      return crane_call_erased(axConstr2, m);
    }
  }

  template <typename P, typename F, typename G>
  static P AxiomInductive_rec(F &&axConstr1, G &&axConstr2,
                              const AxiomInductive &a) {
    return AxiomInductive_rect<P>(axConstr1, axConstr2, a);
  }

  static AxiomInductive use_axiom_inductive();
  static MysteryType axiom_identity(MysteryType x);
  static MysteryType nested_axiom();

  template <typename A> struct list {
    // TYPES
    struct Nil {};

    struct Cons {
      A a0;
      std::shared_ptr<list<A>> a1;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    list() {}

    explicit list(Nil _v) : v_(_v) {}

    explicit list(Cons _v) : v_(std::move(_v)) {}

    template <typename U>
    explicit list(crane::source_node<list<U>> _node)
        : v_([&](const list<U> &_other) -> variant_t {
            if (std::holds_alternative<typename list<U>::Nil>(_other.v())) {
              return Nil{};
            } else {
              const auto &[a0, a1] =
                  std::get<typename list<U>::Cons>(_other.v());
              return Cons{
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const U &>) {
                      return crane_convert<A>(a0);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  nullptr};
            }
          }(_node.value)) {}

    template <typename U>
    list(const list<U> &_other) : list(crane::node_of(_other)) {
      crane::convert_children(
          *this, _other,
          [&](list<A> &_to, const list<U> &_from, auto &_pending) {
            if (auto *_src = std::get_if<typename list<U>::Cons>(&_from.v())) {
              if (_src->a1) {
                std::get<Cons>(_to.v_mut())
                    .a1 = std::make_shared<list<A>>(crane::node_of(*_src->a1));
                _pending.add(std::get<Cons>(_to.v_mut()).a1, _src->a1);
              }
            }
          });
    }

    static list<A> nil() { return list<A>(Nil{}); }

    static list<A> cons(A a0, crane::shared_child_slot<list<A>> a1) {
      return list<A>(Cons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~list() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<list<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<list<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    list(const list &) = default;
    list &operator=(const list &) = default;
    list(list &&) = default;
    list &operator=(list &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename T1, typename F> T1 list_rec(T1 nil0, F &&cons0) const {
      return this->template list_rect<T1>(std::move(nil0), cons0);
    }

    template <typename T1, typename F> T1 list_rect(T1 nil0, F &&cons0) const {
      const list<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const list<A> *_self;
      };

      struct _after_list_rect {
        A a;
        std::shared_ptr<list<A>> l0;
      };

      using _frame = std::variant<_call, _after_list_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Nil>(_self->v())) {
            _result = nil0;
          } else {
            const auto &[a, l0] = std::get<Cons>(_self->v());
            _stack.emplace_back(_after_list_rect{a, l0});
            _stack.emplace_back(_call{l0.get()});
          }
        } else {
          auto [a, l0] = std::move(std::get<_after_list_rect>(_popped));
          _stack.pop_back();
          _result = cons0(a, *l0, std::move(_result));
        }
      }
      return _result;
    }
  };

  static list<MysteryType> axiom_list();

  template <typename A> static A poly_axiom(A x) { return x; }

  static MysteryType use_poly_axiom();
};
