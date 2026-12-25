#pragma once

// Port of stm-core/src/transaction/mod.rs

#include <bsl_cassert.h>
#include <bsl_functional.h>
#include <bsl_map.h>
#include <bsl_memory.h>
#include <bsl_optional.h>
#include <bsl_stdexcept.h>
#include <bsl_type_traits.h>
#include <bsl_utility.h>
#include <bsl_vector.h>

#include "../result.h"
#include "../tvar.h"
#include "control_block.h"
#include "log_var.h"

namespace stm {

/// Mirrors Rust's `TransactionControl` enum.
enum class TransactionControl {
    Retry,
    Abort,
};

/// Transaction tracks all read and written variables.
/// Mirrors Rust's `Transaction` struct.
class Transaction {
public:
    /// Run a function atomically. Equivalent to Rust's `Transaction::with`.
    /// Retries on failure/conflict, blocks on retry until a read var changes.
    ///
    /// Because C++ lacks Rust's `?` operator, the user function returns T directly
    /// and signals retry/failure by throwing StmError (caught internally).
    template <typename T, typename F>
    static T with(F&& f) {
        [[maybe_unused]] auto result = with_control<T>(
            [](StmError) { return TransactionControl::Retry; },
            bsl::forward<F>(f));
        // with Retry control, result is always present
        if constexpr (!std::is_void_v<T>) {
            return bsl::move(*result);
        }
    }

    /// Run with a control function that can abort on errors.
    /// Mirrors Rust's `Transaction::with_control`.  A [void] transaction has
    /// no result to hold, and reports whether it committed as a [bool].
    template <typename T, typename F, typename C>
    static auto with_control(C&& control, F&& f)
        -> std::conditional_t<std::is_void_v<T>, bool, bsl::optional<T>> {
        TransactionGuard guard;

        Transaction transaction;

        while (true) {
            try {
                if constexpr (std::is_void_v<T>) {
                    transaction.run(f);
                    if (transaction.commit()) {
                        return true;
                    }
                } else {
                    T result = transaction.run(f);
                    if (transaction.commit()) {
                        return result;
                    }
                }
            } catch (StmError e) {
                // An inconsistent run says nothing about whether to abort.
                if (control(e) == TransactionControl::Abort &&
                    transaction.is_consistent()) {
                    if constexpr (std::is_void_v<T>) {
                        return false;
                    } else {
                        return bsl::nullopt;
                    }
                }
                if (e == StmError::Retry) {
                    transaction.wait_for_change();
                }
            }

            transaction.clear();
        }
    }

    /// Read a variable within the transaction.
    /// Mirrors Rust's `Transaction::read`.
    template <typename T>
    T read(const TVar<T>& var) {
        auto ctrl = var.control_block();
        auto it = vars_.find(ctrl);

        ArcAny value;
        if (it != vars_.end()) {
            // Variable accessed before — read from log.
            value = it->second.read();
        } else {
            // First access — read from the variable.
            value = var.read_ref_atomic();
            vars_.emplace(ctrl, detail::LogVar::make_read(value));
        }

        return *bsl::static_pointer_cast<T>(value);
    }

    /// Write a variable within the transaction.
    /// Mirrors Rust's `Transaction::write`.
    template <typename T>
    void write(const TVar<T>& var, T value) {
        auto boxed = bsl::static_pointer_cast<void>(
            bsl::make_shared<T>(bsl::move(value)));

        auto ctrl = var.control_block();
        auto it = vars_.find(ctrl);

        if (it != vars_.end()) {
            it->second.write(bsl::move(boxed));
        } else {
            vars_.emplace(ctrl, detail::LogVar::make_write(bsl::move(boxed)));
        }
    }

    /// Combine two computations. If the first retries, run the second.
    /// If both retry, wait on TVars from both.
    /// The second branch counts only if the first would still retry, so what
    /// the first read is checked at commit like any other read. Rust's
    /// `Transaction::or` does not check it.
    template <typename T, typename F1, typename F2>
    T or_(F1&& first, F2&& second) {
        // Backup the current log.
        auto backup_vars = vars_;

        try {
            return first(*this);
        } catch (StmError e) {
            if (e == StmError::Retry) {
                // Swap — restore the original log as current.
                auto failed_vars = bsl::move(vars_);
                vars_ = bsl::move(backup_vars);

                try {
                    T result = second(*this);
                    combine(bsl::move(failed_vars));
                    return result;
                } catch (...) {
                    // The second branch ran only because of what the first
                    // read, so its retry or exception depends on it too.
                    combine(bsl::move(failed_vars));
                    throw;
                }
            }
            throw; // Propagate failure from first.
        }
    }

private:
    using VarMap = bsl::map<bsl::shared_ptr<VarControlBlock>,
                            detail::LogVar, VarControlBlockPtrCmp>;
    VarMap vars_;

    Transaction() = default;

    /// Run the user function. A running transaction can see half of another's
    /// commit, so an exception counts only if everything read still holds.
    /// Otherwise it becomes a failure, and the transaction runs again.
    template <typename F>
    decltype(auto) run(F& f) {
        try {
            return f(*this);
        } catch (StmError) {
            throw;
        } catch (...) {
            if (is_consistent()) {
                throw;
            }
        }
        throw StmError::Failure;
    }

    /// Whether every variable read still has the value that was read. Holds
    /// all the locks at once, taken in the same order as `commit`.
    bool is_consistent() const {
        bsl::vector<bsl::shared_lock<bsl::shared_mutex>> locks;
        for (const auto& [var, log_var] : vars_) {
            if (const ArcAny* original = log_var.original()) {
                locks.emplace_back(var->value_mutex_);
                if (var->value_.get() != original->get()) {
                    return false;
                }
            }
        }
        return true;
    }

    /// Clear the transaction log before retrying.
    void clear() {
        vars_.clear();
    }

    /// Merge reads from a failed `or` branch, to block on and to check at
    /// commit. Rust's `Transaction::combine` drops a read of a variable that
    /// the other branch wrote, so a blocked transaction may never wake.
    void combine(VarMap other) {
        for (auto& [var, value] : other) {
            auto obsolete = bsl::move(value).obsolete();
            if (!obsolete) continue;

            auto it = vars_.find(var);
            if (it == vars_.end()) {
                vars_.emplace(var, bsl::move(*obsolete));
            } else {
                it->second.merge_failed_read(*obsolete->original());
            }
        }
    }

    /// Wait for any read variable to change.
    /// Mirrors Rust's `Transaction::wait_for_change`.
    void wait_for_change() {
        auto ctrl = bsl::make_shared<detail::ControlBlock>();

        // Move vars out (mirrors Rust's mem::replace).
        VarMap vars = bsl::move(vars_);
        vars_ = VarMap{};

        bsl::vector<bsl::shared_ptr<VarControlBlock>> reads;

        bool blocking = true;
        for (auto& [var, log_var] : vars) {
            auto read_val = bsl::move(log_var).into_read_value();
            if (!read_val) continue;

            var->wait(ctrl);

            // Check consistency: has the value changed since we read it?
            {
                bsl::shared_lock<bsl::shared_mutex> lock(var->value_mutex_);
                if (lock && var->value_.get() != read_val->get()) {
                    blocking = false;
                }
            }
            reads.push_back(var);

            if (!blocking) break;
        }

        if (blocking) {
            ctrl->wait();
        }

        // Mark control blocks as dead.
        for (auto& var : reads) {
            var->set_dead();
        }
    }

    /// Commit the transaction log.
    /// Two-phase locking: acquire locks in address order, check read consistency,
    /// write back, wake waiters.
    /// Mirrors Rust's `Transaction::commit`.
    bool commit() {
        // Phase 1: Acquire locks and check consistency.

        // RAII wrappers for the locks we acquire.
        bsl::vector<bsl::shared_lock<bsl::shared_mutex>> read_locks;
        bsl::vector<bsl::unique_lock<bsl::shared_mutex>> write_locks;

        // Track which values to write and which vars were written.
        struct WriteEntry {
            ArcAny value;
            size_t lock_index; // index into write_locks
        };
        bsl::vector<WriteEntry> writes;
        bsl::vector<bsl::shared_ptr<VarControlBlock>> written_vars;

        for (auto& [var, log_var] : vars_) {
            auto& v = log_var.variant();

            if (auto* w = bsl::get_if<detail::Write>(&v)) {
                bsl::unique_lock<bsl::shared_mutex> lock(var->value_mutex_);
                size_t idx = write_locks.size();
                write_locks.push_back(bsl::move(lock));
                writes.push_back({w->value, idx});
                written_vars.push_back(var);

            } else if (auto* row = bsl::get_if<detail::ReadObsoleteWrite>(&v)) {
                bsl::unique_lock<bsl::shared_mutex> lock(var->value_mutex_);
                // Check consistency: the failed branch must still retry.
                if (var->value_.get() != row->original.get()) {
                    return false;
                }
                size_t idx = write_locks.size();
                write_locks.push_back(bsl::move(lock));
                writes.push_back({row->value, idx});
                written_vars.push_back(var);

            } else if (auto* rw = bsl::get_if<detail::ReadWrite>(&v)) {
                bsl::unique_lock<bsl::shared_mutex> lock(var->value_mutex_);
                // Check consistency: original must still be current.
                if (var->value_.get() != rw->original.get()) {
                    return false;
                }
                size_t idx = write_locks.size();
                write_locks.push_back(bsl::move(lock));
                writes.push_back({rw->value, idx});
                written_vars.push_back(var);

            } else if (auto* ro = bsl::get_if<detail::ReadObsolete>(&v)) {
                bsl::shared_lock<bsl::shared_mutex> lock(var->value_mutex_);
                // Check consistency: the failed branch must still retry.
                if (var->value_.get() != ro->value.get()) {
                    return false;
                }
                read_locks.push_back(bsl::move(lock));

            } else if (auto* r = bsl::get_if<detail::Read>(&v)) {
                bsl::shared_lock<bsl::shared_mutex> lock(var->value_mutex_);
                // Check consistency.
                if (var->value_.get() != r->value.get()) {
                    return false;
                }
                read_locks.push_back(bsl::move(lock));
            }
        }

        // Phase 2: Write back and release.

        // Release reads first (mirrors Rust: `drop(read_vec)`).
        read_locks.clear();

        // Write values while still holding write locks.
        {
            size_t write_idx = 0;
            for (auto& [var, log_var] : vars_) {
                auto& v = log_var.variant();
                if (bsl::holds_alternative<detail::Write>(v) ||
                    bsl::holds_alternative<detail::ReadObsoleteWrite>(v) ||
                    bsl::holds_alternative<detail::ReadWrite>(v)) {
                    var->value_ = writes[write_idx].value;
                    write_idx++;
                }
            }
        }

        // Release write locks before waking (implicit via clear).
        write_locks.clear();

        // Wake all threads waiting on written vars.
        for (auto& var : written_vars) {
            var->wake_all();
        }

        return true;
    }

    /// RAII guard that prevents nested transactions.
    /// Mirrors Rust's `TransactionGuard`.
    struct TransactionGuard {
        TransactionGuard() {
            if (running()) {
                throw bsl::logic_error("STM: Nested Transaction");
            }
            running() = true;
        }
        ~TransactionGuard() {
            running() = false;
        }
        TransactionGuard(const TransactionGuard&) = delete;
        TransactionGuard& operator=(const TransactionGuard&) = delete;

    private:
        static bool& running() {
            thread_local bool r = false;
            return r;
        }
    };
};

// Definitions of TVar<T>::read and TVar<T>::write that depend on Transaction.
template <typename T>
T TVar<T>::read(Transaction& tx) const {
    return tx.read(*this);
}

template <typename T>
void TVar<T>::write(Transaction& tx, T value) const {
    tx.write(*this, bsl::move(value));
}

} // namespace stm
