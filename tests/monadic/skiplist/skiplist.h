#pragma once
/// @file

#include "shared_block.h"
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <skipnode.h>
#include <stm_adapter.h>
#include <utility>
#include <variant>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

/// Implementation of `NAxiomsSig` by `nat`
struct Nat {};

template <typename K, typename V> struct SkipList {
  std::shared_ptr<SkipNode<K, V>> sl_head;
  uint64_t sl_max_level;
  stm::TVar<uint64_t> sl_level;
  stm::TVar<uint64_t> sl_length;

  template <typename F0>
  SkipPath<K, V> find_path(F0 &&lt_k, const K &target) const {
    uint64_t lvl = stm::readTVar(this->sl_level);
    SkipPath<K, V> path = SkipPath<K, V>{};
    return SkipList<int, int>::template find_path_aux<K, V>(
        lt_k, this->sl_head, target, lvl, std::move(path));
  }

  template <typename F0, typename F1>
  std::optional<V> lookup(F0 &&lt_k, F1 &&eq_k, const K &k) const {
    SkipPath<K, V> path = this->find_path(lt_k, k);
    std::shared_ptr<SkipNode<K, V>> pred0 = path.get(UINT64_C(0));
    std::optional<std::shared_ptr<SkipNode<K, V>>> nextOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            pred0->forward[UINT64_C(0)]));
    if (nextOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &node = *nextOpt;
      if (eq_k(node->key, k)) {
        return std::make_optional<V>(stm::readTVar<V>(node->value));
      }
      return std::optional<V>();
    } else {
      return std::optional<V>();
    }
  }

  template <typename F0, typename F1>
  void insert(F0 &&lt_k, F1 &&eq_k, const K &k, const V &v,
              uint64_t newLevel) const {
    SkipPath<K, V> path = this->find_path(lt_k, k);
    uint64_t curLvl = stm::readTVar(this->sl_level);
    SkipList<int, int>::template extend_path<K, V>(path, this->sl_head,
                                                   (newLevel + 1), curLvl);
    std::shared_ptr<SkipNode<K, V>> pred0 = path.get(UINT64_C(0));
    std::optional<std::shared_ptr<SkipNode<K, V>>> nextOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            pred0->forward[UINT64_C(0)]));
    if (nextOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &existing = *nextOpt;
      if (eq_k(existing->key, k)) {
        stm::writeTVar<V>(existing->value, v);
        return;
      }
      SkipList<int, int>::template link_node<K, V>(
          std::move(path), this->sl_head,
          SkipNode<K, V>::create(k, v, newLevel));
      if (curLvl < newLevel) {
        stm::writeTVar(this->sl_level, newLevel);
        return;
      }
      return;
    } else {
      SkipList<int, int>::template link_node<K, V>(
          std::move(path), this->sl_head,
          SkipNode<K, V>::create(k, v, newLevel));
      if (curLvl < newLevel) {
        stm::writeTVar(this->sl_level, newLevel);
        return;
      }
      return;
    }
  }

  template <typename F0, typename F1>
  void remove(F0 &&lt_k, F1 &&eq_k, const K &k) const {
    SkipPath<K, V> path = this->find_path(lt_k, k);
    std::shared_ptr<SkipNode<K, V>> pred0 = path.get(UINT64_C(0));
    std::optional<std::shared_ptr<SkipNode<K, V>>> nextOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            pred0->forward[UINT64_C(0)]));
    if (nextOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &node = *nextOpt;
      if (eq_k(node->key, k)) {
        uint64_t curLvl = stm::readTVar(this->sl_level);
        SkipList<int, int>::template extend_path<K, V>(
            path, this->sl_head, (node->level + 1), curLvl);
        SkipList<int, int>::template unlink_node<K, V>(std::move(path), node);
        return;
      }
      return;
    } else {
      return;
    }
  }

  std::optional<std::pair<K, V>> minimum() const {
    std::optional<std::shared_ptr<SkipNode<K, V>>> firstOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[UINT64_C(0)]));
    if (firstOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &node = *firstOpt;
      return std::make_optional<std::pair<K, V>>(
          std::make_pair(node->key, stm::readTVar<V>(node->value)));
    } else {
      return std::optional<std::pair<K, V>>();
    }
  }

  template <typename F0, typename F1>
  bool member_fast(F0 &&lt_k, F1 &&eq_k, const K &k) const {
    uint64_t lvl = stm::readTVar(this->sl_level);
    return SkipList<int, int>::template find_key_aux<K, V>(
        lt_k, eq_k, this->sl_head, k, lvl);
  }

  template <typename F0, typename F1>
  bool member(F0 &&lt_k, F1 &&eq_k, const K &k) const {
    return this->member_fast(lt_k, eq_k, k);
  }

  bool is_empty() const {
    std::optional<std::shared_ptr<SkipNode<K, V>>> firstOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[UINT64_C(0)]));
    return [&]() -> bool {
      if (firstOpt.has_value()) {
        const std::shared_ptr<SkipNode<K, V>> &_x = *firstOpt;
        return false;
      } else {
        return true;
      }
    }();
  }

  uint64_t length() const {
    return SkipList<int, int>::template length_aux<K, V>(
        10000u, ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
                    this->sl_head->forward[UINT64_C(0)])),
        UINT64_C(0));
  }

  template <typename F0, typename F1>
  bool exists_(F0 &&lt_k, F1 &&eq_k, const K &k) const {
    return this->member_fast(lt_k, eq_k, k);
  }

  std::optional<std::shared_ptr<SkipNode<K, V>>> front() const {
    return ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
        this->sl_head->forward[UINT64_C(0)]));
  }

  std::optional<std::shared_ptr<SkipNode<K, V>>> back() const {
    std::optional<std::shared_ptr<SkipNode<K, V>>> firstOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[UINT64_C(0)]));
    if (firstOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &first = *firstOpt;
      return SkipList<int, int>::template find_last_aux<K, V>(10000u, first);
    } else {
      return std::optional<std::shared_ptr<SkipNode<K, V>>>();
    }
  }

  std::optional<std::pair<K, V>> pop_front() const {
    std::optional<std::shared_ptr<SkipNode<K, V>>> firstOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[UINT64_C(0)]));
    if (firstOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &node = *firstOpt;
      SkipList<int, int>::template unlink_first_from_head<K, V>(
          this->sl_head, node, node->level);
      return std::make_optional<std::pair<K, V>>(
          std::make_pair(node->key, stm::readTVar<V>(node->value)));
    } else {
      return std::optional<std::pair<K, V>>();
    }
  }

  uint64_t remove_all() const {
    uint64_t count = SkipList<int, int>::template remove_all_aux<K, V>(
        10000u, this->sl_head, UINT64_C(0));
    stm::writeTVar(this->sl_level, UINT64_C(0));
    return count;
  }

  template <typename F0, typename F1>
  void add(F0 &&lt_k, F1 &&eq_k, const K &k, const V &v,
           uint64_t newLevel) const {
    this->insert(lt_k, eq_k, k, v, newLevel);
  }

  template <typename F0, typename F1>
  bool add_unique(F0 &&lt_k, F1 &&eq_k, const K &k, const V &v,
                  uint64_t newLevel) const {
    SkipPath<K, V> path = this->find_path(lt_k, k);
    uint64_t curLvl = stm::readTVar(this->sl_level);
    SkipList<int, int>::template extend_path<K, V>(path, this->sl_head,
                                                   (newLevel + 1), curLvl);
    std::shared_ptr<SkipNode<K, V>> pred0 = path.get(UINT64_C(0));
    std::optional<std::shared_ptr<SkipNode<K, V>>> nextOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            pred0->forward[UINT64_C(0)]));
    if (nextOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &existing = *nextOpt;
      if (eq_k(existing->key, k)) {
        return false;
      }
      SkipList<int, int>::template link_node<K, V>(
          std::move(path), this->sl_head,
          SkipNode<K, V>::create(k, v, newLevel));
      [&]() -> void {
        if (curLvl < newLevel) {
          stm::writeTVar(this->sl_level, newLevel);
          return;
        }
        return;
      }();
      return true;
    } else {
      SkipList<int, int>::template link_node<K, V>(
          std::move(path), this->sl_head,
          SkipNode<K, V>::create(k, v, newLevel));
      [&]() -> void {
        if (curLvl < newLevel) {
          stm::writeTVar(this->sl_level, newLevel);
          return;
        }
        return;
      }();
      return true;
    }
  }

  template <typename F0, typename F1>
  std::optional<std::shared_ptr<SkipNode<K, V>>> find(F0 &&lt_k, F1 &&eq_k,
                                                      const K &k) const {
    SkipPath<K, V> path = this->find_path(lt_k, k);
    std::shared_ptr<SkipNode<K, V>> pred0 = path.get(UINT64_C(0));
    std::optional<std::shared_ptr<SkipNode<K, V>>> nextOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            pred0->forward[UINT64_C(0)]));
    if (nextOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &node = *nextOpt;
      if (eq_k(node->key, k)) {
        return std::make_optional<std::shared_ptr<SkipNode<K, V>>>(node);
      }
      return std::optional<std::shared_ptr<SkipNode<K, V>>>();
    } else {
      return std::optional<std::shared_ptr<SkipNode<K, V>>>();
    }
  }

  template <typename F0>
  std::optional<std::shared_ptr<SkipNode<K, V>>>
  previous(F0 &&eq_k, const std::shared_ptr<SkipNode<K, V>> &pair) const {
    std::optional<std::shared_ptr<SkipNode<K, V>>> firstOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[UINT64_C(0)]));
    if (firstOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &first = *firstOpt;
      if (eq_k(first->key, pair->key)) {
        return std::optional<std::shared_ptr<SkipNode<K, V>>>();
      }
      return SkipList<int, int>::template find_prev_aux<K, V>(
          eq_k, 10000u, first, this->sl_head, pair->key);
    } else {
      return std::optional<std::shared_ptr<SkipNode<K, V>>>();
    }
  }

  template <typename F0>
  std::optional<std::shared_ptr<SkipNode<K, V>>>
  find_lower_bound(F0 &&lt_k, const K &k) const {
    SkipPath<K, V> path = this->find_path(lt_k, k);
    std::shared_ptr<SkipNode<K, V>> pred0 = path.get(UINT64_C(0));
    std::optional<std::shared_ptr<SkipNode<K, V>>> nextOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            pred0->forward[UINT64_C(0)]));
    if (nextOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &node = *nextOpt;
      return std::make_optional<std::shared_ptr<SkipNode<K, V>>>(node);
    } else {
      return std::optional<std::shared_ptr<SkipNode<K, V>>>();
    }
  }

  template <typename F0, typename F1>
  std::optional<std::shared_ptr<SkipNode<K, V>>>
  find_upper_bound(F0 &&lt_k, F1 &&eq_k, const K &k) const {
    SkipPath<K, V> path = this->find_path(lt_k, k);
    std::shared_ptr<SkipNode<K, V>> pred0 = path.get(UINT64_C(0));
    std::optional<std::shared_ptr<SkipNode<K, V>>> nextOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            pred0->forward[UINT64_C(0)]));
    if (nextOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &node = *nextOpt;
      if (eq_k(node->key, k)) {
        return ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            node->forward[UINT64_C(0)]));
      }
      return std::make_optional<std::shared_ptr<SkipNode<K, V>>>(node);
    } else {
      return std::optional<std::shared_ptr<SkipNode<K, V>>>();
    }
  }

  template <typename F0, typename F1>
  bool remove_pair(F0 &&lt_k, F1 &&eq_k,
                   const std::shared_ptr<SkipNode<K, V>> &pair) const {
    K k = pair->key;
    SkipPath<K, V> path = this->find_path(lt_k, k);
    uint64_t curLvl = stm::readTVar(this->sl_level);
    std::shared_ptr<SkipNode<K, V>> pred0 = path.get(UINT64_C(0));
    std::optional<std::shared_ptr<SkipNode<K, V>>> nextOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            pred0->forward[UINT64_C(0)]));
    if (nextOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &node = *nextOpt;
      if (eq_k(node->key, std::move(k))) {
        SkipList<int, int>::template extend_path<K, V>(
            path, this->sl_head, (node->level + 1), curLvl);
        SkipList<int, int>::template unlink_node<K, V>(std::move(path), node);
        return true;
      }
      return false;
    } else {
      return false;
    }
  }

  template <typename F0, typename F1>
  std::pair<std::shared_ptr<SkipNode<K, V>>, bool>
  bde_add(F0 &&lt_k, F1 &&eq_k, const K &key0, const V &data0,
          uint64_t level) const {
    SkipPath<K, V> path = this->find_path(lt_k, key0);
    uint64_t curLvl = stm::readTVar(this->sl_level);
    SkipList<int, int>::template extend_path<K, V>(path, this->sl_head,
                                                   (level + 1), curLvl);
    std::optional<std::shared_ptr<SkipNode<K, V>>> curFront =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[UINT64_C(0)]));
    bool isNewFront;
    if (curFront.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &frontNode = *curFront;
      isNewFront = lt_k(key0, frontNode->key);
    } else {
      isNewFront = true;
    }
    std::shared_ptr<SkipNode<K, V>> pred0 = path.get(UINT64_C(0));
    std::optional<std::shared_ptr<SkipNode<K, V>>> nextOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            pred0->forward[UINT64_C(0)]));
    if (nextOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &existing = *nextOpt;
      if (eq_k(existing->key, key0)) {
        stm::writeTVar<V>(existing->value, data0);
        return std::make_pair(existing, false);
      } else {
        std::shared_ptr<SkipNode<K, V>> newN =
            SkipNode<K, V>::create(key0, data0, level);
        SkipList<int, int>::template link_node<K, V>(std::move(path),
                                                     this->sl_head, newN);
        [&]() -> void {
          if (curLvl < level) {
            stm::writeTVar(this->sl_level, level);
            return;
          }
          return;
        }();
        return std::make_pair(std::move(newN), isNewFront);
      }
    } else {
      std::shared_ptr<SkipNode<K, V>> newN =
          SkipNode<K, V>::create(key0, data0, level);
      SkipList<int, int>::template link_node<K, V>(std::move(path),
                                                   this->sl_head, newN);
      [&]() -> void {
        if (curLvl < level) {
          stm::writeTVar(this->sl_level, level);
          return;
        }
        return;
      }();
      return std::make_pair(std::move(newN), isNewFront);
    }
  }

  template <typename F0, typename F1>
  std::pair<std::pair<uint64_t, std::optional<std::shared_ptr<SkipNode<K, V>>>>,
            bool> bde_add_unique(F0 &&lt_k, F1 &&eq_k, const K &key0,
                                 const V &data0, uint64_t level) const {
    SkipPath<K, V> path = this->find_path(lt_k, key0);
    uint64_t curLvl = stm::readTVar(this->sl_level);
    SkipList<int, int>::template extend_path<K, V>(path, this->sl_head,
                                                   (level + 1), curLvl);
    std::optional<std::shared_ptr<SkipNode<K, V>>> curFront =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[UINT64_C(0)]));
    bool isNewFront;
    if (curFront.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &frontNode = *curFront;
      isNewFront = lt_k(key0, frontNode->key);
    } else {
      isNewFront = true;
    }
    std::shared_ptr<SkipNode<K, V>> pred0 = path.get(UINT64_C(0));
    std::optional<std::shared_ptr<SkipNode<K, V>>> nextOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            pred0->forward[UINT64_C(0)]));
    if (nextOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &existing = *nextOpt;
      if (eq_k(existing->key, key0)) {
        return std::make_pair(
            std::make_pair(SkipList<int, int>::e_duplicate,
                           std::optional<std::shared_ptr<SkipNode<K, V>>>()),
            false);
      } else {
        std::shared_ptr<SkipNode<K, V>> newN =
            SkipNode<K, V>::create(key0, data0, level);
        SkipList<int, int>::template link_node<K, V>(std::move(path),
                                                     this->sl_head, newN);
        [&]() -> void {
          if (curLvl < level) {
            stm::writeTVar(this->sl_level, level);
            return;
          }
          return;
        }();
        return std::make_pair(
            std::make_pair(SkipList<int, int>::e_success,
                           std::make_optional<std::shared_ptr<SkipNode<K, V>>>(
                               std::move(newN))),
            isNewFront);
      }
    } else {
      std::shared_ptr<SkipNode<K, V>> newN =
          SkipNode<K, V>::create(key0, data0, level);
      SkipList<int, int>::template link_node<K, V>(std::move(path),
                                                   this->sl_head, newN);
      [&]() -> void {
        if (curLvl < level) {
          stm::writeTVar(this->sl_level, level);
          return;
        }
        return;
      }();
      return std::make_pair(std::make_pair(
          SkipList<int, int>::e_success,
          std::make_optional<std::shared_ptr<SkipNode<K, V>>>(std::move(newN))),
                            isNewFront);
    }
  }

  template <typename F0, typename F1>
  std::pair<uint64_t, std::optional<std::shared_ptr<SkipNode<K, V>>>>
  bde_find(F0 &&lt_k, F1 &&eq_k, const K &key0) const {
    SkipPath<K, V> path = this->find_path(lt_k, key0);
    std::shared_ptr<SkipNode<K, V>> pred0 = path.get(UINT64_C(0));
    std::optional<std::shared_ptr<SkipNode<K, V>>> nextOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            pred0->forward[UINT64_C(0)]));
    if (nextOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &node = *nextOpt;
      if (eq_k(node->key, key0)) {
        return std::make_pair(
            SkipList<int, int>::e_success,
            std::make_optional<std::shared_ptr<SkipNode<K, V>>>(node));
      }
      return std::make_pair(SkipList<int, int>::e_not_found,
                            std::optional<std::shared_ptr<SkipNode<K, V>>>());
    } else {
      return std::make_pair(SkipList<int, int>::e_not_found,
                            std::optional<std::shared_ptr<SkipNode<K, V>>>());
    }
  }

  std::pair<uint64_t, std::optional<std::shared_ptr<SkipNode<K, V>>>>
  bde_front() const {
    std::optional<std::shared_ptr<SkipNode<K, V>>> frontOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[UINT64_C(0)]));
    if (frontOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &node = *frontOpt;
      return std::make_pair(
          SkipList<int, int>::e_success,
          std::make_optional<std::shared_ptr<SkipNode<K, V>>>(node));
    } else {
      return std::make_pair(SkipList<int, int>::e_not_found,
                            std::optional<std::shared_ptr<SkipNode<K, V>>>());
    }
  }

  std::pair<uint64_t, std::optional<std::shared_ptr<SkipNode<K, V>>>>
  bde_back() const {
    std::optional<std::shared_ptr<SkipNode<K, V>>> backOpt = this->back();
    if (backOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &node = *backOpt;
      return std::make_pair(
          SkipList<int, int>::e_success,
          std::make_optional<std::shared_ptr<SkipNode<K, V>>>(node));
    } else {
      return std::make_pair(SkipList<int, int>::e_not_found,
                            std::optional<std::shared_ptr<SkipNode<K, V>>>());
    }
  }

  std::pair<uint64_t, std::optional<std::shared_ptr<SkipNode<K, V>>>>
  bde_pop_front() const {
    std::optional<std::shared_ptr<SkipNode<K, V>>> firstOpt =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[UINT64_C(0)]));
    if (firstOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &node = *firstOpt;
      SkipList<int, int>::template unlink_first_from_head<K, V>(
          this->sl_head, node, node->level);
      return std::make_pair(
          SkipList<int, int>::e_success,
          std::make_optional<std::shared_ptr<SkipNode<K, V>>>(node));
    } else {
      return std::make_pair(SkipList<int, int>::e_not_found,
                            std::optional<std::shared_ptr<SkipNode<K, V>>>());
    }
  }

  template <typename F0, typename F1>
  uint64_t bde_remove(F0 &&lt_k, F1 &&eq_k,
                      const std::shared_ptr<SkipNode<K, V>> &pair) const {
    bool result = this->remove_pair(lt_k, eq_k, pair);
    if (result) {
      return SkipList<int, int>::e_success;
    }
    return SkipList<int, int>::e_not_found;
  }

  uint64_t bde_remove_all() const { return this->remove_all(); }

  template <typename F0, typename F1>
  bool bde_exists(F0 &&lt_k, F1 &&eq_k, const K &key0) const {
    return this->member_fast(lt_k, eq_k, key0);
  }

  bool bde_is_empty() const { return this->is_empty(); }

  uint64_t bde_length() const { return this->length(); }

  template <typename F0>
  std::pair<uint64_t, std::optional<std::shared_ptr<SkipNode<K, V>>>>
  bde_previous(F0 &&eq_k, const std::shared_ptr<SkipNode<K, V>> &pair) const {
    std::optional<std::shared_ptr<SkipNode<K, V>>> prevOpt =
        this->previous(eq_k, pair);
    if (prevOpt.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &node = *prevOpt;
      return std::make_pair(
          SkipList<int, int>::e_success,
          std::make_optional<std::shared_ptr<SkipNode<K, V>>>(node));
    } else {
      return std::make_pair(SkipList<int, int>::e_not_found,
                            std::optional<std::shared_ptr<SkipNode<K, V>>>());
    }
  }

  template <typename F0>
  std::pair<uint64_t, std::optional<std::shared_ptr<SkipNode<K, V>>>>
  bde_find_lower_bound(F0 &&lt_k, const K &key0) const {
    std::optional<std::shared_ptr<SkipNode<K, V>>> result =
        this->find_lower_bound(lt_k, key0);
    if (result.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &node = *result;
      return std::make_pair(
          SkipList<int, int>::e_success,
          std::make_optional<std::shared_ptr<SkipNode<K, V>>>(node));
    } else {
      return std::make_pair(SkipList<int, int>::e_not_found,
                            std::optional<std::shared_ptr<SkipNode<K, V>>>());
    }
  }

  template <typename F0, typename F1>
  std::pair<uint64_t, std::optional<std::shared_ptr<SkipNode<K, V>>>>
  bde_find_upper_bound(F0 &&lt_k, F1 &&eq_k, const K &key0) const {
    std::optional<std::shared_ptr<SkipNode<K, V>>> result =
        this->find_upper_bound(lt_k, eq_k, key0);
    if (result.has_value()) {
      const std::shared_ptr<SkipNode<K, V>> &node = *result;
      return std::make_pair(
          SkipList<int, int>::e_success,
          std::make_optional<std::shared_ptr<SkipNode<K, V>>>(node));
    } else {
      return std::make_pair(SkipList<int, int>::e_not_found,
                            std::optional<std::shared_ptr<SkipNode<K, V>>>());
    }
  }

  template <typename T1, typename T2, typename F0>
  static std::shared_ptr<SkipNode<T1, T2>>
  find_pred_go(F0 &&lt_k, uint64_t fuel,
               const std::shared_ptr<SkipNode<T1, T2>> &curr, const T1 &target,
               uint64_t level) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    std::shared_ptr<SkipNode<T1, T2>> _loop_curr = curr;
    while (true) {
      if (fuel <= 0) {
        return _loop_curr;
      }
      uint64_t fuel_ = fuel - 1;
      std::optional<std::shared_ptr<SkipNode<T1, T2>>> nextOpt =
          ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<T1, T2>>>(
              _loop_curr->forward[level]));
      if (nextOpt.has_value()) {
        const std::shared_ptr<SkipNode<T1, T2>> &next0 = *nextOpt;
        if (lt_k(next0->key, target)) {
          _loop_curr = next0;
          fuel = fuel_;
        } else {
          return _loop_curr;
        }
      } else {
        return _loop_curr;
      }
    }
  }

  template <typename T1, typename T2, typename F0>
  static std::shared_ptr<SkipNode<T1, T2>>
  find_pred(F0 &&lt_k, const std::shared_ptr<SkipNode<T1, T2>> &curr,
            const T1 &target, uint64_t level) {
    return SkipList<int, int>::template find_pred_go<T1, T2>(lt_k, 10000u, curr,
                                                             target, level);
  }

  template <typename T1, typename T2, typename F0>
  static SkipPath<T1, T2>
  find_path_aux(F0 &&lt_k, const std::shared_ptr<SkipNode<T1, T2>> &curr,
                const T1 &target, uint64_t level,
                const SkipPath<T1, T2> &path) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    std::shared_ptr<SkipNode<T1, T2>> _loop_curr = curr;
    while (true) {
      std::shared_ptr<SkipNode<T1, T2>> pred =
          SkipList<int, int>::template find_pred<T1, T2>(lt_k, _loop_curr,
                                                         target, level);
      path.set(level, pred);
      if (level <= 0) {
        return path;
      }
      uint64_t level_ = level - 1;
      level = level_;
      _loop_curr = std::move(pred);
    }
  }

  template <typename T1, typename T2>
  static void link_at_level(const std::shared_ptr<SkipNode<T1, T2>> &pred,
                            const std::shared_ptr<SkipNode<T1, T2>> &new_node,
                            uint64_t level) {
    std::optional<std::shared_ptr<SkipNode<T1, T2>>> oldNext = ptr_to_opt(
        stm::readTVar<std::shared_ptr<SkipNode<T1, T2>>>(pred->forward[level]));
    stm::writeTVar<std::shared_ptr<SkipNode<T1, T2>>>(
        pred->forward[level],
        opt_to_ptr(
            std::make_optional<std::shared_ptr<SkipNode<T1, T2>>>(new_node)));
    stm::writeTVar<std::shared_ptr<SkipNode<T1, T2>>>(new_node->forward[level],
                                                      opt_to_ptr(oldNext));
  }

  template <typename T1, typename T2>
  static void link_node_aux(
      const SkipPath<T1, T2> &path, const std::shared_ptr<SkipNode<T1, T2>> &,
      const std::shared_ptr<SkipNode<T1, T2>> &new_node, uint64_t level) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    while (true) {
      std::shared_ptr<SkipNode<T1, T2>> pred = path.get(level);
      SkipList<int, int>::template link_at_level<T1, T2>(std::move(pred),
                                                         new_node, level);
      if (level <= 0) {
        return;
      }
      uint64_t level_ = level - 1;
      level = level_;
    }
  }

  template <typename T1, typename T2>
  static void extend_path_aux(const SkipPath<T1, T2> &path,
                              const std::shared_ptr<SkipNode<T1, T2>> &head,
                              uint64_t level, uint64_t maxLevel) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    while (true) {
      if (level <= 0) {
        path.set(UINT64_C(0), head);
        return;
      }
      uint64_t level_ = level - 1;
      path.set(level, head);
      if (maxLevel <= level_) {
        level = level_;
      } else {
        return;
      }
    }
  }

  template <typename T1, typename T2>
  static void extend_path(const SkipPath<T1, T2> &path,
                          const std::shared_ptr<SkipNode<T1, T2>> &head,
                          uint64_t needed, uint64_t currentMax) {
    if (needed <= ((currentMax + 1))) {
      return;
    }
    SkipList<int, int>::template extend_path_aux<T1, T2>(
        path, head, std::sub_sat(needed, UINT64_C(1)), currentMax + 1);
  }

  template <typename T1, typename T2>
  static void link_node(const SkipPath<T1, T2> &path,
                        const std::shared_ptr<SkipNode<T1, T2>> &head,
                        const std::shared_ptr<SkipNode<T1, T2>> &new_node) {
    uint64_t lvl = new_node->level;
    SkipList<int, int>::template link_node_aux<T1, T2>(path, head, new_node,
                                                       lvl);
  }

  template <typename T1, typename T2>
  static void unlink_at_level(const std::shared_ptr<SkipNode<T1, T2>> &pred,
                              const std::shared_ptr<SkipNode<T1, T2>> &target,
                              uint64_t level) {
    std::optional<std::shared_ptr<SkipNode<T1, T2>>> targetNext =
        ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<T1, T2>>>(
            target->forward[level]));
    stm::writeTVar<std::shared_ptr<SkipNode<T1, T2>>>(pred->forward[level],
                                                      opt_to_ptr(targetNext));
  }

  template <typename T1, typename T2>
  static void unlink_node_aux(const SkipPath<T1, T2> &path,
                              const std::shared_ptr<SkipNode<T1, T2>> &target,
                              uint64_t level) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    while (true) {
      std::shared_ptr<SkipNode<T1, T2>> pred = path.get(level);
      SkipList<int, int>::template unlink_at_level<T1, T2>(std::move(pred),
                                                           target, level);
      if (level <= 0) {
        return;
      }
      uint64_t level_ = level - 1;
      level = level_;
    }
  }

  template <typename T1, typename T2>
  static void unlink_node(const SkipPath<T1, T2> &path,
                          const std::shared_ptr<SkipNode<T1, T2>> &target) {
    uint64_t lvl = target->level;
    SkipList<int, int>::template unlink_node_aux<T1, T2>(path, target, lvl);
  }

  template <typename T1, typename T2, typename F0, typename F1>
  static bool find_key_aux(F0 &&lt_k, F1 &&eq_k,
                           const std::shared_ptr<SkipNode<T1, T2>> &curr,
                           const T1 &target, uint64_t level) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    std::shared_ptr<SkipNode<T1, T2>> _loop_curr = curr;
    while (true) {
      std::shared_ptr<SkipNode<T1, T2>> pred =
          SkipList<int, int>::template find_pred<T1, T2>(lt_k, _loop_curr,
                                                         target, level);
      if (level <= 0) {
        std::optional<std::shared_ptr<SkipNode<T1, T2>>> nextOpt =
            ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<T1, T2>>>(
                pred->forward[UINT64_C(0)]));
        if (nextOpt.has_value()) {
          const std::shared_ptr<SkipNode<T1, T2>> &node = *nextOpt;
          return eq_k(node->key, target);
        } else {
          return false;
        }
      } else {
        uint64_t level_ = level - 1;
        level = level_;
        _loop_curr = std::move(pred);
      }
    }
  }

  template <typename T1, typename T2>
  static uint64_t
  length_aux(uint64_t fuel,
             const std::optional<std::shared_ptr<SkipNode<T1, T2>>> &node,
             uint64_t acc) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    std::optional<std::shared_ptr<SkipNode<T1, T2>>> _loop_node = node;
    while (true) {
      if (fuel <= 0) {
        return acc;
      }
      uint64_t fuel_ = fuel - 1;
      if (_loop_node.has_value()) {
        const std::shared_ptr<SkipNode<T1, T2>> &n = *_loop_node;
        std::optional<std::shared_ptr<SkipNode<T1, T2>>> nextOpt =
            ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<T1, T2>>>(
                n->forward[UINT64_C(0)]));
        acc = (acc + 1);
        _loop_node = std::move(nextOpt);
        fuel = fuel_;
      } else {
        return acc;
      }
    }
  }

  template <typename T1, typename T2>
  static std::optional<std::shared_ptr<SkipNode<T1, T2>>>
  find_last_aux(uint64_t fuel, const std::shared_ptr<SkipNode<T1, T2>> &curr) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    std::shared_ptr<SkipNode<T1, T2>> _loop_curr = curr;
    while (true) {
      if (fuel <= 0) {
        return std::make_optional<std::shared_ptr<SkipNode<T1, T2>>>(_loop_curr);
      }
      uint64_t fuel_ = fuel - 1;
      std::optional<std::shared_ptr<SkipNode<T1, T2>>> nextOpt =
          ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<T1, T2>>>(
              _loop_curr->forward[UINT64_C(0)]));
      if (nextOpt.has_value()) {
        const std::shared_ptr<SkipNode<T1, T2>> &next0 = *nextOpt;
        _loop_curr = next0;
        fuel = fuel_;
      } else {
        return std::make_optional<std::shared_ptr<SkipNode<T1, T2>>>(_loop_curr);
      }
    }
  }

  template <typename T1, typename T2>
  static void
  unlink_first_from_head(const std::shared_ptr<SkipNode<T1, T2>> &head,
                         const std::shared_ptr<SkipNode<T1, T2>> &node,
                         uint64_t lvl) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    while (true) {
      std::optional<std::shared_ptr<SkipNode<T1, T2>>> nodeNext = ptr_to_opt(
          stm::readTVar<std::shared_ptr<SkipNode<T1, T2>>>(node->forward[lvl]));
      stm::writeTVar<std::shared_ptr<SkipNode<T1, T2>>>(head->forward[lvl],
                                                        opt_to_ptr(nodeNext));
      if (lvl <= 0) {
        return;
      }
      uint64_t lvl_ = lvl - 1;
      lvl = lvl_;
    }
  }

  template <typename T1, typename T2>
  static void
  unlink_node_at_all_levels(const std::shared_ptr<SkipNode<T1, T2>> &head,
                            const std::shared_ptr<SkipNode<T1, T2>> &node,
                            uint64_t lvl) {
    SkipList<int, int>::template unlink_first_from_head<T1, T2>(head, node,
                                                                lvl);
  }

  template <typename T1, typename T2>
  static uint64_t remove_all_aux(uint64_t fuel,
                                 const std::shared_ptr<SkipNode<T1, T2>> &head,
                                 uint64_t acc) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    while (true) {
      if (fuel <= 0) {
        return acc;
      }
      uint64_t fuel_ = fuel - 1;
      std::optional<std::shared_ptr<SkipNode<T1, T2>>> firstOpt =
          ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<T1, T2>>>(
              head->forward[UINT64_C(0)]));
      if (firstOpt.has_value()) {
        const std::shared_ptr<SkipNode<T1, T2>> &node = *firstOpt;
        SkipList<int, int>::template unlink_node_at_all_levels<T1, T2>(
            head, node, node->level);
        acc = (acc + 1);
        fuel = fuel_;
      } else {
        return acc;
      }
    }
  }

  template <typename T1, typename T2>
  static std::optional<std::shared_ptr<SkipNode<T1, T2>>>
  next(const std::shared_ptr<SkipNode<T1, T2>> &pair) {
    return ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<T1, T2>>>(
        pair->forward[UINT64_C(0)]));
  }

  template <typename T1, typename T2, typename F0>
  static std::optional<std::shared_ptr<SkipNode<T1, T2>>>
  find_prev_aux(F0 &&eq_k, uint64_t fuel,
                const std::shared_ptr<SkipNode<T1, T2>> &curr,
                const std::shared_ptr<SkipNode<T1, T2>> &, const T1 &target) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    std::shared_ptr<SkipNode<T1, T2>> _loop_curr = curr;
    while (true) {
      if (fuel <= 0) {
        return std::optional<std::shared_ptr<SkipNode<T1, T2>>>();
      }
      uint64_t fuel_ = fuel - 1;
      std::optional<std::shared_ptr<SkipNode<T1, T2>>> nextOpt =
          ptr_to_opt(stm::readTVar<std::shared_ptr<SkipNode<T1, T2>>>(
              _loop_curr->forward[UINT64_C(0)]));
      if (nextOpt.has_value()) {
        const std::shared_ptr<SkipNode<T1, T2>> &next0 = *nextOpt;
        if (eq_k(next0->key, target)) {
          return std::make_optional<std::shared_ptr<SkipNode<T1, T2>>>(
              _loop_curr);
        }
        std::shared_ptr<SkipNode<T1, T2>> _next_curr = next0;
        fuel = fuel_;
        _loop_curr = std::move(_next_curr);
      } else {
        return std::optional<std::shared_ptr<SkipNode<T1, T2>>>();
      }
    }
  }

  template <typename T1, typename T2>
  static T1 key(const std::shared_ptr<SkipNode<T1, T2>> &pair) {
    return pair->key;
  }

  template <typename T1, typename T2>
  static T2 data(const std::shared_ptr<SkipNode<T1, T2>> &pair) {
    return stm::readTVar<T2>(pair->value);
  }

  static constexpr uint64_t e_success = 0;
  static constexpr uint64_t e_not_found = 1;
  static constexpr uint64_t e_duplicate = 2;
  static constexpr uint64_t e_invalid = 3;

  template <typename T1, typename T2>
  static std::pair<uint64_t, std::optional<std::shared_ptr<SkipNode<T1, T2>>>>
  bde_next(const std::shared_ptr<SkipNode<T1, T2>> &pair) {
    std::optional<std::shared_ptr<SkipNode<T1, T2>>> nextOpt =
        SkipList<int, int>::template next<T1, T2>(pair);
    if (nextOpt.has_value()) {
      const std::shared_ptr<SkipNode<T1, T2>> &node = *nextOpt;
      return std::make_pair(
          SkipList<int, int>::e_success,
          std::make_optional<std::shared_ptr<SkipNode<T1, T2>>>(node));
    } else {
      return std::make_pair(SkipList<int, int>::e_not_found,
                            std::optional<std::shared_ptr<SkipNode<T1, T2>>>());
    }
  }

  template <typename T1, typename T2>
  static SkipList<T1, T2> create(const T1 &dummyKey, const T2 &dummyVal) {
    std::shared_ptr<SkipNode<T1, T2>> headNode = SkipNode<T1, T2>::create(
        dummyKey, dummyVal, std::sub_sat<uint64_t>(16u, UINT64_C(1)));
    stm::TVar<uint64_t> lvlTV = stm::newTVar<uint64_t>(UINT64_C(0));
    stm::TVar<uint64_t> lenTV = stm::newTVar<uint64_t>(UINT64_C(0));
    return SkipList<T1, T2>{std::move(headNode), 16u, std::move(lvlTV),
                            std::move(lenTV)};
  }

  template <typename T1, typename T2>
  static SkipList<T1, T2> create_io(const T1 &dummyKey, const T2 &dummyVal) {
    return stm::atomically([&] {
      return SkipList<int, int>::template create<T1, T2>(dummyKey, dummyVal);
    });
  }
};

struct SkipListTest {
  static bool nat_lt(uint64_t x0_, uint64_t x1_);
  static bool nat_eq(uint64_t x0_, uint64_t x1_);
  static bool stm_test_insert_lookup();
  static bool stm_test_delete();
  static bool stm_test_update();
  static bool stm_test_minimum();
  static bool stm_test_length_is_empty();
  static bool stm_test_front_back();
  static bool stm_test_pop_front();
  static bool stm_test_add_unique();
  static bool stm_test_find();
  static bool stm_test_navigation();
  static bool stm_test_bounds();
  static bool stm_test_remove_all();
  static bool stm_test_bde_api();
  static bool test_insert_lookup();
  static bool test_delete();
  static bool test_update();
  static bool test_minimum();
  static bool test_length_is_empty();
  static bool test_front_back();
  static bool test_pop_front();
  static bool test_add_unique();
  static bool test_find();
  static bool test_navigation();
  static bool test_bounds();
  static bool test_remove_all();
  static bool test_bde_api();
  static uint64_t run_tests();
};
