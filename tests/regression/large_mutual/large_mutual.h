#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct LargeMutual {
  struct stmt;
  struct expr;
  struct bexpr;

  struct stmt {
    // TYPES
    struct SAssign {
      uint64_t a0;
      std::shared_ptr<expr> a1;
    };

    struct SSeq {
      std::shared_ptr<stmt> a0;
      std::shared_ptr<stmt> a1;
    };

    struct SIf {
      std::shared_ptr<bexpr> a0;
      std::shared_ptr<stmt> a1;
      std::shared_ptr<stmt> a2;
    };

    struct SWhile {
      std::shared_ptr<bexpr> a0;
      std::shared_ptr<stmt> a1;
    };

    struct SSkip {};

    using variant_t = std::variant<SAssign, SSeq, SIf, SWhile, SSkip>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    stmt() {}

    explicit stmt(SAssign _v) : v_(std::move(_v)) {}

    explicit stmt(SSeq _v) : v_(std::move(_v)) {}

    explicit stmt(SIf _v) : v_(std::move(_v)) {}

    explicit stmt(SWhile _v) : v_(std::move(_v)) {}

    explicit stmt(SSkip _v) : v_(_v) {}

    static stmt sassign(uint64_t a0, expr a1) {
      return stmt(SAssign{a0, std::make_shared<expr>(std::move(a1))});
    }

    static stmt sseq(crane::shared_child_slot<stmt> a0,
                     crane::shared_child_slot<stmt> a1) {
      return stmt(SSeq{a0.take(), a1.take()});
    }

    static stmt sif(bexpr a0, crane::shared_child_slot<stmt> a1,
                    crane::shared_child_slot<stmt> a2) {
      return stmt(
          SIf{std::make_shared<bexpr>(std::move(a0)), a1.take(), a2.take()});
    }

    static stmt swhile(bexpr a0, crane::shared_child_slot<stmt> a1) {
      return stmt(SWhile{std::make_shared<bexpr>(std::move(a0)), a1.take()});
    }

    static stmt sskip() { return stmt(SSkip{}); }

    // MANIPULATORS
    ~stmt() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<SAssign>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<SSeq>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<SIf>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
          }
        }
        if (auto *_alt = std::get_if<SWhile>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<stmt>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<expr>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<expr::EAdd>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
              }
              if (auto *_alt = std::get_if<expr::EMul>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
              }
              if (auto *_alt = std::get_if<expr::ECond>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
                if (_alt->a2 && _alt->a2.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a2));
                }
              }
            }
          } else {
            if (auto *_sp = crane::any_cast<std::shared_ptr<bexpr>>(&_cur)) {
              if (*_sp && _sp->use_count() == 1) {
                auto &_pv = (*_sp)->v_mut();
                if (auto *_alt = std::get_if<bexpr::BEq>(&_pv)) {
                  if (_alt->a0 && _alt->a0.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a0));
                  }
                  if (_alt->a1 && _alt->a1.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a1));
                  }
                }
                if (auto *_alt = std::get_if<bexpr::BLt>(&_pv)) {
                  if (_alt->a0 && _alt->a0.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a0));
                  }
                  if (_alt->a1 && _alt->a1.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a1));
                  }
                }
                if (auto *_alt = std::get_if<bexpr::BAnd>(&_pv)) {
                  if (_alt->a0 && _alt->a0.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a0));
                  }
                  if (_alt->a1 && _alt->a1.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a1));
                  }
                }
                if (auto *_alt = std::get_if<bexpr::BOr>(&_pv)) {
                  if (_alt->a0 && _alt->a0.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a0));
                  }
                  if (_alt->a1 && _alt->a1.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a1));
                  }
                }
                if (auto *_alt = std::get_if<bexpr::BNot>(&_pv)) {
                  if (_alt->a0 && _alt->a0.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a0));
                  }
                }
              }
            }
          }
        }
      }
    }

    stmt(const stmt &) = default;
    stmt &operator=(const stmt &) = default;
    stmt(stmt &&) = default;
    stmt &operator=(stmt &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct expr {
    // TYPES
    struct ENum {
      uint64_t a0;
    };

    struct EVar {
      uint64_t a0;
    };

    struct EAdd {
      std::shared_ptr<expr> a0;
      std::shared_ptr<expr> a1;
    };

    struct EMul {
      std::shared_ptr<expr> a0;
      std::shared_ptr<expr> a1;
    };

    struct ECond {
      std::shared_ptr<bexpr> a0;
      std::shared_ptr<expr> a1;
      std::shared_ptr<expr> a2;
    };

    using variant_t = std::variant<ENum, EVar, EAdd, EMul, ECond>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    expr() {}

    explicit expr(ENum _v) : v_(std::move(_v)) {}

    explicit expr(EVar _v) : v_(std::move(_v)) {}

    explicit expr(EAdd _v) : v_(std::move(_v)) {}

    explicit expr(EMul _v) : v_(std::move(_v)) {}

    explicit expr(ECond _v) : v_(std::move(_v)) {}

    static expr ENum_(uint64_t a0) { return expr(ENum{a0}); }

    static expr evar(uint64_t a0) { return expr(EVar{a0}); }

    static expr eadd(crane::shared_child_slot<expr> a0,
                     crane::shared_child_slot<expr> a1) {
      return expr(EAdd{a0.take(), a1.take()});
    }

    static expr emul(crane::shared_child_slot<expr> a0,
                     crane::shared_child_slot<expr> a1) {
      return expr(EMul{a0.take(), a1.take()});
    }

    static expr econd(bexpr a0, crane::shared_child_slot<expr> a1,
                      crane::shared_child_slot<expr> a2) {
      return expr(
          ECond{std::make_shared<bexpr>(std::move(a0)), a1.take(), a2.take()});
    }

    // MANIPULATORS
    ~expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<EAdd>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<EMul>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<ECond>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<expr>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<stmt>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<stmt::SAssign>(&_pv)) {
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
              }
              if (auto *_alt = std::get_if<stmt::SSeq>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
              }
              if (auto *_alt = std::get_if<stmt::SIf>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
                if (_alt->a2 && _alt->a2.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a2));
                }
              }
              if (auto *_alt = std::get_if<stmt::SWhile>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
              }
            }
          } else {
            if (auto *_sp = crane::any_cast<std::shared_ptr<bexpr>>(&_cur)) {
              if (*_sp && _sp->use_count() == 1) {
                auto &_pv = (*_sp)->v_mut();
                if (auto *_alt = std::get_if<bexpr::BEq>(&_pv)) {
                  if (_alt->a0 && _alt->a0.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a0));
                  }
                  if (_alt->a1 && _alt->a1.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a1));
                  }
                }
                if (auto *_alt = std::get_if<bexpr::BLt>(&_pv)) {
                  if (_alt->a0 && _alt->a0.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a0));
                  }
                  if (_alt->a1 && _alt->a1.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a1));
                  }
                }
                if (auto *_alt = std::get_if<bexpr::BAnd>(&_pv)) {
                  if (_alt->a0 && _alt->a0.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a0));
                  }
                  if (_alt->a1 && _alt->a1.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a1));
                  }
                }
                if (auto *_alt = std::get_if<bexpr::BOr>(&_pv)) {
                  if (_alt->a0 && _alt->a0.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a0));
                  }
                  if (_alt->a1 && _alt->a1.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a1));
                  }
                }
                if (auto *_alt = std::get_if<bexpr::BNot>(&_pv)) {
                  if (_alt->a0 && _alt->a0.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a0));
                  }
                }
              }
            }
          }
        }
      }
    }

    expr(const expr &) = default;
    expr &operator=(const expr &) = default;
    expr(expr &&) = default;
    expr &operator=(expr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct bexpr {
    // TYPES
    struct BTrue {};

    struct BFalse {};

    struct BEq {
      std::shared_ptr<expr> a0;
      std::shared_ptr<expr> a1;
    };

    struct BLt {
      std::shared_ptr<expr> a0;
      std::shared_ptr<expr> a1;
    };

    struct BAnd {
      std::shared_ptr<bexpr> a0;
      std::shared_ptr<bexpr> a1;
    };

    struct BOr {
      std::shared_ptr<bexpr> a0;
      std::shared_ptr<bexpr> a1;
    };

    struct BNot {
      std::shared_ptr<bexpr> a0;
    };

    using variant_t = std::variant<BTrue, BFalse, BEq, BLt, BAnd, BOr, BNot>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    bexpr() {}

    explicit bexpr(BTrue _v) : v_(_v) {}

    explicit bexpr(BFalse _v) : v_(_v) {}

    explicit bexpr(BEq _v) : v_(std::move(_v)) {}

    explicit bexpr(BLt _v) : v_(std::move(_v)) {}

    explicit bexpr(BAnd _v) : v_(std::move(_v)) {}

    explicit bexpr(BOr _v) : v_(std::move(_v)) {}

    explicit bexpr(BNot _v) : v_(std::move(_v)) {}

    static bexpr btrue() { return bexpr(BTrue{}); }

    static bexpr bfalse() { return bexpr(BFalse{}); }

    static bexpr beq(expr a0, expr a1) {
      return bexpr(BEq{std::make_shared<expr>(std::move(a0)),
                       std::make_shared<expr>(std::move(a1))});
    }

    static bexpr blt(expr a0, expr a1) {
      return bexpr(BLt{std::make_shared<expr>(std::move(a0)),
                       std::make_shared<expr>(std::move(a1))});
    }

    static bexpr band(crane::shared_child_slot<bexpr> a0,
                      crane::shared_child_slot<bexpr> a1) {
      return bexpr(BAnd{a0.take(), a1.take()});
    }

    static bexpr bor(crane::shared_child_slot<bexpr> a0,
                     crane::shared_child_slot<bexpr> a1) {
      return bexpr(BOr{a0.take(), a1.take()});
    }

    static bexpr bnot(crane::shared_child_slot<bexpr> a0) {
      return bexpr(BNot{a0.take()});
    }

    // MANIPULATORS
    ~bexpr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<BEq>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<BLt>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<BAnd>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<BOr>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<BNot>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<bexpr>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<stmt>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<stmt::SAssign>(&_pv)) {
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
              }
              if (auto *_alt = std::get_if<stmt::SSeq>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
              }
              if (auto *_alt = std::get_if<stmt::SIf>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
                if (_alt->a2 && _alt->a2.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a2));
                }
              }
              if (auto *_alt = std::get_if<stmt::SWhile>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
              }
            }
          } else {
            if (auto *_sp = crane::any_cast<std::shared_ptr<expr>>(&_cur)) {
              if (*_sp && _sp->use_count() == 1) {
                auto &_pv = (*_sp)->v_mut();
                if (auto *_alt = std::get_if<expr::EAdd>(&_pv)) {
                  if (_alt->a0 && _alt->a0.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a0));
                  }
                  if (_alt->a1 && _alt->a1.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a1));
                  }
                }
                if (auto *_alt = std::get_if<expr::EMul>(&_pv)) {
                  if (_alt->a0 && _alt->a0.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a0));
                  }
                  if (_alt->a1 && _alt->a1.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a1));
                  }
                }
                if (auto *_alt = std::get_if<expr::ECond>(&_pv)) {
                  if (_alt->a0 && _alt->a0.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a0));
                  }
                  if (_alt->a1 && _alt->a1.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a1));
                  }
                  if (_alt->a2 && _alt->a2.use_count() == 1) {
                    _stack.push_back(std::move(_alt->a2));
                  }
                }
              }
            }
          }
        }
      }
    }

    bexpr(const bexpr &) = default;
    bexpr &operator=(const bexpr &) = default;
    bexpr(bexpr &&) = default;
    bexpr &operator=(bexpr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G, typename H, typename I>
  static P stmt_rect(F &&sAssign, G &&sSeq, H &&sIf, I &&sWhile, P sSkip,
                     const stmt &s) {
    if (std::holds_alternative<stmt::SAssign>(s.v())) {
      const auto &[n, e] = std::get<stmt::SAssign>(s.v());
      return sAssign(n, *e);
    } else if (std::holds_alternative<stmt::SSeq>(s.v())) {
      const auto &[s0, s1] = std::get<stmt::SSeq>(s.v());
      return sSeq(*s0, stmt_rect<P>(sAssign, sSeq, sIf, sWhile, sSkip, *s0),
                  *s1, stmt_rect<P>(sAssign, sSeq, sIf, sWhile, sSkip, *s1));
    } else if (std::holds_alternative<stmt::SIf>(s.v())) {
      const auto &[b, s0, s1] = std::get<stmt::SIf>(s.v());
      return sIf(*b, *s0, stmt_rect<P>(sAssign, sSeq, sIf, sWhile, sSkip, *s0),
                 *s1, stmt_rect<P>(sAssign, sSeq, sIf, sWhile, sSkip, *s1));
    } else if (std::holds_alternative<stmt::SWhile>(s.v())) {
      const auto &[b, s0] = std::get<stmt::SWhile>(s.v());
      return sWhile(*b, *s0, stmt_rect<P>(sAssign, sSeq, sIf, sWhile,
                                          std::move(sSkip), *s0));
    } else {
      return sSkip;
    }
  }

  template <typename P, typename F, typename G, typename H, typename I>
  static P stmt_rec(F &&sAssign, G &&sSeq, H &&sIf, I &&sWhile, P sSkip,
                    const stmt &s) {
    return stmt_rect<P>(sAssign, sSeq, sIf, sWhile, std::move(sSkip), s);
  }

  template <typename P, typename F, typename G, typename H, typename I,
            typename J>
    requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &>
  static P expr_rect(F &&eNum, G &&eVar, H &&eAdd, I &&eMul, J &&eCond,
                     const expr &e) {
    if (std::holds_alternative<expr::ENum>(e.v())) {
      const auto &[n] = std::get<expr::ENum>(e.v());
      return eNum(n);
    } else if (std::holds_alternative<expr::EVar>(e.v())) {
      const auto &[n] = std::get<expr::EVar>(e.v());
      return eVar(n);
    } else if (std::holds_alternative<expr::EAdd>(e.v())) {
      const auto &[e0, e1] = std::get<expr::EAdd>(e.v());
      return eAdd(*e0, expr_rect<P>(eNum, eVar, eAdd, eMul, eCond, *e0), *e1,
                  expr_rect<P>(eNum, eVar, eAdd, eMul, eCond, *e1));
    } else if (std::holds_alternative<expr::EMul>(e.v())) {
      const auto &[e0, e1] = std::get<expr::EMul>(e.v());
      return eMul(*e0, expr_rect<P>(eNum, eVar, eAdd, eMul, eCond, *e0), *e1,
                  expr_rect<P>(eNum, eVar, eAdd, eMul, eCond, *e1));
    } else {
      const auto &[b, e0, e1] = std::get<expr::ECond>(e.v());
      return eCond(*b, *e0, expr_rect<P>(eNum, eVar, eAdd, eMul, eCond, *e0),
                   *e1, expr_rect<P>(eNum, eVar, eAdd, eMul, eCond, *e1));
    }
  }

  template <typename P, typename F, typename G, typename H, typename I,
            typename J>
  static P expr_rec(F &&eNum, G &&eVar, H &&eAdd, I &&eMul, J &&eCond,
                    const expr &e) {
    return expr_rect<P>(eNum, eVar, eAdd, eMul, eCond, e);
  }

  template <typename P, typename F, typename G, typename H, typename I,
            typename J>
  static P bexpr_rect(P bTrue, P bFalse, F &&bEq, G &&bLt, H &&bAnd, I &&bOr,
                      J &&bNot, const bexpr &b) {
    if (std::holds_alternative<bexpr::BTrue>(b.v())) {
      return bTrue;
    } else if (std::holds_alternative<bexpr::BFalse>(b.v())) {
      return bFalse;
    } else if (std::holds_alternative<bexpr::BEq>(b.v())) {
      const auto &[e, e0] = std::get<bexpr::BEq>(b.v());
      return bEq(*e, *e0);
    } else if (std::holds_alternative<bexpr::BLt>(b.v())) {
      const auto &[e, e0] = std::get<bexpr::BLt>(b.v());
      return bLt(*e, *e0);
    } else if (std::holds_alternative<bexpr::BAnd>(b.v())) {
      const auto &[b0, b1] = std::get<bexpr::BAnd>(b.v());
      return bAnd(
          *b0, bexpr_rect<P>(bTrue, bFalse, bEq, bLt, bAnd, bOr, bNot, *b0),
          *b1, bexpr_rect<P>(bTrue, bFalse, bEq, bLt, bAnd, bOr, bNot, *b1));
    } else if (std::holds_alternative<bexpr::BOr>(b.v())) {
      const auto &[b0, b1] = std::get<bexpr::BOr>(b.v());
      return bOr(
          *b0, bexpr_rect<P>(bTrue, bFalse, bEq, bLt, bAnd, bOr, bNot, *b0),
          *b1, bexpr_rect<P>(bTrue, bFalse, bEq, bLt, bAnd, bOr, bNot, *b1));
    } else {
      const auto &[b0] = std::get<bexpr::BNot>(b.v());
      return bNot(*b0, bexpr_rect<P>(std::move(bTrue), std::move(bFalse), bEq,
                                     bLt, bAnd, bOr, bNot, *b0));
    }
  }

  template <typename P, typename F, typename G, typename H, typename I,
            typename J>
  static P bexpr_rec(P bTrue, P bFalse, F &&bEq, G &&bLt, H &&bAnd, I &&bOr,
                     J &&bNot, const bexpr &b) {
    return bexpr_rect<P>(std::move(bTrue), std::move(bFalse), bEq, bLt, bAnd,
                         bOr, bNot, b);
  }

  static uint64_t expr_size(const expr &e);
  static uint64_t bexpr_size(const bexpr &b);
  static uint64_t stmt_size(const stmt &s);
  static inline const expr test_expr =
      expr::eadd(expr::ENum_(1), expr::emul(expr::ENum_(2), expr::ENum_(3)));
  static inline const bexpr test_bexpr =
      bexpr::band(bexpr::beq(expr::evar(0), expr::ENum_(5)),
                  bexpr::blt(expr::evar(1), expr::ENum_(10)));
  static inline const stmt test_stmt =
      stmt::sseq(stmt::sassign(0, expr::ENum_(42)),
                 stmt::sif(bexpr::beq(expr::evar(0), expr::ENum_(42)),
                           stmt::sskip(), stmt::sassign(0, expr::ENum_(0))));
  static inline const uint64_t test_expr_size = expr_size(test_expr);
  static inline const uint64_t test_bexpr_size = bexpr_size(test_bexpr);
  static inline const uint64_t test_stmt_size = stmt_size(test_stmt);
};
