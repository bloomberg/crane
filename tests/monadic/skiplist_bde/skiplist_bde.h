#pragma once
/// @file

#include "shared_block.h"
#include <bsl_concepts.h>
#include <bsl_functional.h>
#include <bsl_iostream.h>
#include <bsl_memory.h>
#include <bsl_optional.h>
#include <bsl_stdexcept.h>
#include <bsl_string.h>
#include <bsl_type_traits.h>
#include <bsl_utility.h>
#include <bsl_variant.h>
#include <bsl_vector.h>
#include <skipnode.h>
#include <stm_adapter.h>
#include <utility>
#include <variant>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

using namespace BloombergLP;
template <class From, class To>
concept convertible_to = bsl::is_convertible<From, To>::value;

template <class T, class U>
concept same_as = bsl::is_same<T, U>::value && bsl::is_same<U, T>::value;

/// Implementation of `NAxiomsSig` by `nat`
struct Nat {};

template <typename K, typename V> struct SkipList {
  bsl::shared_ptr<SkipNode<K, V>> sl_head;
  unsigned int sl_max_level;
  stm::TVar<unsigned int> sl_level;
  stm::TVar<unsigned int> sl_length;

  template <typename F0>
  SkipPath<K, V> find_path(F0 &&lt_k, const K &target) const {
    unsigned int lvl = stm::readTVar(this->sl_level);
    SkipPath<K, V> path = SkipPath<K, V>{};
    return SkipList<int, int>::template find_path_aux<K, V>(
        lt_k, this->sl_head, target, lvl, bsl::move(path));
  }

  template <typename F0, typename F1>
  bsl::optional<V> lookup(F0 &&lt_k, F1 &&eq_k, const K &k) const {
    SkipPath<K, V> path = this->find_path(lt_k, k);
    bsl::shared_ptr<SkipNode<K, V>> pred0 = path.get(0u);
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> nextOpt = ptr_to_opt(
        stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(pred0->forward[0u]));
    if (nextOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &node = *nextOpt;
      if (eq_k(node->key, k)) {
        return bsl::make_optional<V>(stm::readTVar<V>(node->value));
      }
      return bsl::optional<V>();
    } else {
      return bsl::optional<V>();
    }
  }

  template <typename F0, typename F1>
  void insert(F0 &&lt_k, F1 &&eq_k, const K &k, const V &v,
              unsigned int newLevel) const {
    SkipPath<K, V> path = this->find_path(lt_k, k);
    unsigned int curLvl = stm::readTVar(this->sl_level);
    SkipList<int, int>::template extend_path<K, V>(path, this->sl_head,
                                                   (newLevel + 1), curLvl);
    bsl::shared_ptr<SkipNode<K, V>> pred0 = path.get(0u);
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> nextOpt = ptr_to_opt(
        stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(pred0->forward[0u]));
    if (nextOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &existing = *nextOpt;
      if (eq_k(existing->key, k)) {
        stm::writeTVar<V>(existing->value, v);
        return;
      }
      SkipList<int, int>::template link_node<K, V>(
          bsl::move(path), this->sl_head,
          SkipNode<K, V>::create(k, v, newLevel));
      if (curLvl < newLevel) {
        stm::writeTVar(this->sl_level, newLevel);
        return;
      }
      return;
    } else {
      SkipList<int, int>::template link_node<K, V>(
          bsl::move(path), this->sl_head,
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
    bsl::shared_ptr<SkipNode<K, V>> pred0 = path.get(0u);
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> nextOpt = ptr_to_opt(
        stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(pred0->forward[0u]));
    if (nextOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &node = *nextOpt;
      if (eq_k(node->key, k)) {
        unsigned int curLvl = stm::readTVar(this->sl_level);
        SkipList<int, int>::template extend_path<K, V>(
            path, this->sl_head, (node->level + 1), curLvl);
        SkipList<int, int>::template unlink_node<K, V>(bsl::move(path), node);
        return;
      }
      return;
    } else {
      return;
    }
  }

  bsl::optional<bsl::pair<K, V>> minimum() const {
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> firstOpt =
        ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[0u]));
    if (firstOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &node = *firstOpt;
      return bsl::make_optional<bsl::pair<K, V>>(
          bsl::pair<K, V>(node->key, stm::readTVar<V>(node->value)));
    } else {
      return bsl::optional<bsl::pair<K, V>>();
    }
  }

  template <typename F0, typename F1>
  bool member_fast(F0 &&lt_k, F1 &&eq_k, const K &k) const {
    unsigned int lvl = stm::readTVar(this->sl_level);
    return SkipList<int, int>::template find_key_aux<K, V>(
        lt_k, eq_k, this->sl_head, k, lvl);
  }

  template <typename F0, typename F1>
  bool member(F0 &&lt_k, F1 &&eq_k, const K &k) const {
    return this->member_fast(lt_k, eq_k, k);
  }

  bool is_empty() const {
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> firstOpt =
        ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[0u]));
    return [&]() -> bool {
      if (firstOpt.has_value()) {
        const bsl::shared_ptr<SkipNode<K, V>> &_x = *firstOpt;
        return false;
      } else {
        return true;
      }
    }();
  }

  unsigned int length() const {
    return SkipList<int, int>::template length_aux<K, V>(
        10000u, ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(
                    this->sl_head->forward[0u])),
        0u);
  }

  template <typename F0, typename F1>
  bool exists_(F0 &&lt_k, F1 &&eq_k, const K &k) const {
    return this->member_fast(lt_k, eq_k, k);
  }

  bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> front() const {
    return ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(
        this->sl_head->forward[0u]));
  }

  bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> back() const {
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> firstOpt =
        ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[0u]));
    if (firstOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &first = *firstOpt;
      return SkipList<int, int>::template find_last_aux<K, V>(10000u, first);
    } else {
      return bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>();
    }
  }

  bsl::optional<bsl::pair<K, V>> pop_front() const {
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> firstOpt =
        ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[0u]));
    if (firstOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &node = *firstOpt;
      SkipList<int, int>::template unlink_first_from_head<K, V>(
          this->sl_head, node, node->level);
      return bsl::make_optional<bsl::pair<K, V>>(
          bsl::pair<K, V>(node->key, stm::readTVar<V>(node->value)));
    } else {
      return bsl::optional<bsl::pair<K, V>>();
    }
  }

  unsigned int remove_all() const {
    unsigned int count = SkipList<int, int>::template remove_all_aux<K, V>(
        10000u, this->sl_head, 0u);
    stm::writeTVar(this->sl_level, 0u);
    return count;
  }

  template <typename F0, typename F1>
  void add(F0 &&lt_k, F1 &&eq_k, const K &k, const V &v,
           unsigned int newLevel) const {
    this->insert(lt_k, eq_k, k, v, newLevel);
  }

  template <typename F0, typename F1>
  bool add_unique(F0 &&lt_k, F1 &&eq_k, const K &k, const V &v,
                  unsigned int newLevel) const {
    SkipPath<K, V> path = this->find_path(lt_k, k);
    unsigned int curLvl = stm::readTVar(this->sl_level);
    SkipList<int, int>::template extend_path<K, V>(path, this->sl_head,
                                                   (newLevel + 1), curLvl);
    bsl::shared_ptr<SkipNode<K, V>> pred0 = path.get(0u);
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> nextOpt = ptr_to_opt(
        stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(pred0->forward[0u]));
    if (nextOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &existing = *nextOpt;
      if (eq_k(existing->key, k)) {
        return false;
      }
      SkipList<int, int>::template link_node<K, V>(
          bsl::move(path), this->sl_head,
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
          bsl::move(path), this->sl_head,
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
  bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> find(F0 &&lt_k, F1 &&eq_k,
                                                      const K &k) const {
    SkipPath<K, V> path = this->find_path(lt_k, k);
    bsl::shared_ptr<SkipNode<K, V>> pred0 = path.get(0u);
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> nextOpt = ptr_to_opt(
        stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(pred0->forward[0u]));
    if (nextOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &node = *nextOpt;
      if (eq_k(node->key, k)) {
        return bsl::make_optional<bsl::shared_ptr<SkipNode<K, V>>>(node);
      }
      return bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>();
    } else {
      return bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>();
    }
  }

  template <typename F0>
  bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>
  previous(F0 &&eq_k, const bsl::shared_ptr<SkipNode<K, V>> &pair) const {
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> firstOpt =
        ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[0u]));
    if (firstOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &first = *firstOpt;
      if (eq_k(first->key, pair->key)) {
        return bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>();
      }
      return SkipList<int, int>::template find_prev_aux<K, V>(
          eq_k, 10000u, first, this->sl_head, pair->key);
    } else {
      return bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>();
    }
  }

  template <typename F0>
  bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>
  find_lower_bound(F0 &&lt_k, const K &k) const {
    SkipPath<K, V> path = this->find_path(lt_k, k);
    bsl::shared_ptr<SkipNode<K, V>> pred0 = path.get(0u);
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> nextOpt = ptr_to_opt(
        stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(pred0->forward[0u]));
    if (nextOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &node = *nextOpt;
      return bsl::make_optional<bsl::shared_ptr<SkipNode<K, V>>>(node);
    } else {
      return bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>();
    }
  }

  template <typename F0, typename F1>
  bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>
  find_upper_bound(F0 &&lt_k, F1 &&eq_k, const K &k) const {
    SkipPath<K, V> path = this->find_path(lt_k, k);
    bsl::shared_ptr<SkipNode<K, V>> pred0 = path.get(0u);
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> nextOpt = ptr_to_opt(
        stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(pred0->forward[0u]));
    if (nextOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &node = *nextOpt;
      if (eq_k(node->key, k)) {
        return ptr_to_opt(
            stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(node->forward[0u]));
      }
      return bsl::make_optional<bsl::shared_ptr<SkipNode<K, V>>>(node);
    } else {
      return bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>();
    }
  }

  template <typename F0, typename F1>
  bool remove_pair(F0 &&lt_k, F1 &&eq_k,
                   const bsl::shared_ptr<SkipNode<K, V>> &pair) const {
    K k = pair->key;
    SkipPath<K, V> path = this->find_path(lt_k, k);
    unsigned int curLvl = stm::readTVar(this->sl_level);
    bsl::shared_ptr<SkipNode<K, V>> pred0 = path.get(0u);
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> nextOpt = ptr_to_opt(
        stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(pred0->forward[0u]));
    if (nextOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &node = *nextOpt;
      if (eq_k(node->key, bsl::move(k))) {
        SkipList<int, int>::template extend_path<K, V>(
            path, this->sl_head, (node->level + 1), curLvl);
        SkipList<int, int>::template unlink_node<K, V>(bsl::move(path), node);
        return true;
      }
      return false;
    } else {
      return false;
    }
  }

  template <typename F0, typename F1>
  bsl::pair<bsl::shared_ptr<SkipNode<K, V>>, bool>
  bde_add(F0 &&lt_k, F1 &&eq_k, const K &key0, const V &data0,
          unsigned int level) const {
    SkipPath<K, V> path = this->find_path(lt_k, key0);
    unsigned int curLvl = stm::readTVar(this->sl_level);
    SkipList<int, int>::template extend_path<K, V>(path, this->sl_head,
                                                   (level + 1), curLvl);
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> curFront =
        ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[0u]));
    bool isNewFront;
    if (curFront.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &frontNode = *curFront;
      isNewFront = lt_k(key0, frontNode->key);
    } else {
      isNewFront = true;
    }
    bsl::shared_ptr<SkipNode<K, V>> pred0 = path.get(0u);
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> nextOpt = ptr_to_opt(
        stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(pred0->forward[0u]));
    if (nextOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &existing = *nextOpt;
      if (eq_k(existing->key, key0)) {
        stm::writeTVar<V>(existing->value, data0);
        return bsl::pair<bsl::shared_ptr<SkipNode<K, V>>, bool>(existing,
                                                                false);
      } else {
        bsl::shared_ptr<SkipNode<K, V>> newN =
            SkipNode<K, V>::create(key0, data0, level);
        SkipList<int, int>::template link_node<K, V>(bsl::move(path),
                                                     this->sl_head, newN);
        [&]() -> void {
          if (curLvl < level) {
            stm::writeTVar(this->sl_level, level);
            return;
          }
          return;
        }();
        return bsl::pair<bsl::shared_ptr<SkipNode<K, V>>, bool>(bsl::move(newN),
                                                                isNewFront);
      }
    } else {
      bsl::shared_ptr<SkipNode<K, V>> newN =
          SkipNode<K, V>::create(key0, data0, level);
      SkipList<int, int>::template link_node<K, V>(bsl::move(path),
                                                   this->sl_head, newN);
      [&]() -> void {
        if (curLvl < level) {
          stm::writeTVar(this->sl_level, level);
          return;
        }
        return;
      }();
      return bsl::pair<bsl::shared_ptr<SkipNode<K, V>>, bool>(bsl::move(newN),
                                                              isNewFront);
    }
  }

  template <typename F0, typename F1>
  bsl::pair<
      bsl::pair<unsigned int, bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>,
      bool> bde_add_unique(F0 &&lt_k, F1 &&eq_k, const K &key0, const V &data0,
                           unsigned int level) const {
    SkipPath<K, V> path = this->find_path(lt_k, key0);
    unsigned int curLvl = stm::readTVar(this->sl_level);
    SkipList<int, int>::template extend_path<K, V>(path, this->sl_head,
                                                   (level + 1), curLvl);
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> curFront =
        ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[0u]));
    bool isNewFront;
    if (curFront.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &frontNode = *curFront;
      isNewFront = lt_k(key0, frontNode->key);
    } else {
      isNewFront = true;
    }
    bsl::shared_ptr<SkipNode<K, V>> pred0 = path.get(0u);
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> nextOpt = ptr_to_opt(
        stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(pred0->forward[0u]));
    if (nextOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &existing = *nextOpt;
      if (eq_k(existing->key, key0)) {
        return bsl::pair<bsl::pair<
            unsigned int, bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>,
                         bool>(bsl::pair<
            unsigned int, bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
            SkipList<int, int>::e_duplicate,
            bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>()),
                               false);
      } else {
        bsl::shared_ptr<SkipNode<K, V>> newN =
            SkipNode<K, V>::create(key0, data0, level);
        SkipList<int, int>::template link_node<K, V>(bsl::move(path),
                                                     this->sl_head, newN);
        [&]() -> void {
          if (curLvl < level) {
            stm::writeTVar(this->sl_level, level);
            return;
          }
          return;
        }();
        return bsl::pair<bsl::pair<
            unsigned int, bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>,
                         bool>(
            bsl::pair<unsigned int,
                      bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
                SkipList<int, int>::e_success,
                bsl::make_optional<bsl::shared_ptr<SkipNode<K, V>>>(
                    bsl::move(newN))),
            isNewFront);
      }
    } else {
      bsl::shared_ptr<SkipNode<K, V>> newN =
          SkipNode<K, V>::create(key0, data0, level);
      SkipList<int, int>::template link_node<K, V>(bsl::move(path),
                                                   this->sl_head, newN);
      [&]() -> void {
        if (curLvl < level) {
          stm::writeTVar(this->sl_level, level);
          return;
        }
        return;
      }();
      return bsl::pair<
          bsl::pair<unsigned int,
                    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>,
          bool>(bsl::pair<unsigned int,
                          bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
          SkipList<int, int>::e_success,
          bsl::make_optional<bsl::shared_ptr<SkipNode<K, V>>>(bsl::move(newN))),
                isNewFront);
    }
  }

  template <typename F0, typename F1>
  bsl::pair<unsigned int, bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>
  bde_find(F0 &&lt_k, F1 &&eq_k, const K &key0) const {
    SkipPath<K, V> path = this->find_path(lt_k, key0);
    bsl::shared_ptr<SkipNode<K, V>> pred0 = path.get(0u);
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> nextOpt = ptr_to_opt(
        stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(pred0->forward[0u]));
    if (nextOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &node = *nextOpt;
      if (eq_k(node->key, key0)) {
        return bsl::pair<unsigned int,
                         bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
            SkipList<int, int>::e_success,
            bsl::make_optional<bsl::shared_ptr<SkipNode<K, V>>>(node));
      }
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
          SkipList<int, int>::e_not_found,
          bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>());
    } else {
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
          SkipList<int, int>::e_not_found,
          bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>());
    }
  }

  bsl::pair<unsigned int, bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>
  bde_front() const {
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> frontOpt =
        ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[0u]));
    if (frontOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &node = *frontOpt;
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
          SkipList<int, int>::e_success,
          bsl::make_optional<bsl::shared_ptr<SkipNode<K, V>>>(node));
    } else {
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
          SkipList<int, int>::e_not_found,
          bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>());
    }
  }

  bsl::pair<unsigned int, bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>
  bde_back() const {
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> backOpt = this->back();
    if (backOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &node = *backOpt;
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
          SkipList<int, int>::e_success,
          bsl::make_optional<bsl::shared_ptr<SkipNode<K, V>>>(node));
    } else {
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
          SkipList<int, int>::e_not_found,
          bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>());
    }
  }

  bsl::pair<unsigned int, bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>
  bde_pop_front() const {
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> firstOpt =
        ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<K, V>>>(
            this->sl_head->forward[0u]));
    if (firstOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &node = *firstOpt;
      SkipList<int, int>::template unlink_first_from_head<K, V>(
          this->sl_head, node, node->level);
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
          SkipList<int, int>::e_success,
          bsl::make_optional<bsl::shared_ptr<SkipNode<K, V>>>(node));
    } else {
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
          SkipList<int, int>::e_not_found,
          bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>());
    }
  }

  template <typename F0, typename F1>
  unsigned int bde_remove(F0 &&lt_k, F1 &&eq_k,
                          const bsl::shared_ptr<SkipNode<K, V>> &pair) const {
    bool result = this->remove_pair(lt_k, eq_k, pair);
    if (result) {
      return SkipList<int, int>::e_success;
    }
    return SkipList<int, int>::e_not_found;
  }

  unsigned int bde_remove_all() const { return this->remove_all(); }

  template <typename F0, typename F1>
  bool bde_exists(F0 &&lt_k, F1 &&eq_k, const K &key0) const {
    return this->member_fast(lt_k, eq_k, key0);
  }

  bool bde_is_empty() const { return this->is_empty(); }

  unsigned int bde_length() const { return this->length(); }

  template <typename F0>
  bsl::pair<unsigned int, bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>
  bde_previous(F0 &&eq_k, const bsl::shared_ptr<SkipNode<K, V>> &pair) const {
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> prevOpt =
        this->previous(eq_k, pair);
    if (prevOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &node = *prevOpt;
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
          SkipList<int, int>::e_success,
          bsl::make_optional<bsl::shared_ptr<SkipNode<K, V>>>(node));
    } else {
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
          SkipList<int, int>::e_not_found,
          bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>());
    }
  }

  template <typename F0>
  bsl::pair<unsigned int, bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>
  bde_find_lower_bound(F0 &&lt_k, const K &key0) const {
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> result =
        this->find_lower_bound(lt_k, key0);
    if (result.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &node = *result;
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
          SkipList<int, int>::e_success,
          bsl::make_optional<bsl::shared_ptr<SkipNode<K, V>>>(node));
    } else {
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
          SkipList<int, int>::e_not_found,
          bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>());
    }
  }

  template <typename F0, typename F1>
  bsl::pair<unsigned int, bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>
  bde_find_upper_bound(F0 &&lt_k, F1 &&eq_k, const K &key0) const {
    bsl::optional<bsl::shared_ptr<SkipNode<K, V>>> result =
        this->find_upper_bound(lt_k, eq_k, key0);
    if (result.has_value()) {
      const bsl::shared_ptr<SkipNode<K, V>> &node = *result;
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
          SkipList<int, int>::e_success,
          bsl::make_optional<bsl::shared_ptr<SkipNode<K, V>>>(node));
    } else {
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>>(
          SkipList<int, int>::e_not_found,
          bsl::optional<bsl::shared_ptr<SkipNode<K, V>>>());
    }
  }

  template <typename T1, typename T2, typename F0>
  static bsl::shared_ptr<SkipNode<T1, T2>>
  find_pred_go(F0 &&lt_k, unsigned int fuel,
               const bsl::shared_ptr<SkipNode<T1, T2>> &curr, const T1 &target,
               unsigned int level) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    bsl::shared_ptr<SkipNode<T1, T2>> _loop_curr = curr;
    while (true) {
      if (fuel <= 0) {
        return _loop_curr;
      }
      unsigned int fuel_ = fuel - 1;
      bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>> nextOpt =
          ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<T1, T2>>>(
              _loop_curr->forward[level]));
      if (nextOpt.has_value()) {
        const bsl::shared_ptr<SkipNode<T1, T2>> &next0 = *nextOpt;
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
  static bsl::shared_ptr<SkipNode<T1, T2>>
  find_pred(F0 &&lt_k, const bsl::shared_ptr<SkipNode<T1, T2>> &curr,
            const T1 &target, unsigned int level) {
    return SkipList<int, int>::template find_pred_go<T1, T2>(lt_k, 10000u, curr,
                                                             target, level);
  }

  template <typename T1, typename T2, typename F0>
  static SkipPath<T1, T2>
  find_path_aux(F0 &&lt_k, const bsl::shared_ptr<SkipNode<T1, T2>> &curr,
                const T1 &target, unsigned int level,
                const SkipPath<T1, T2> &path) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    bsl::shared_ptr<SkipNode<T1, T2>> _loop_curr = curr;
    while (true) {
      bsl::shared_ptr<SkipNode<T1, T2>> pred =
          SkipList<int, int>::template find_pred<T1, T2>(lt_k, _loop_curr,
                                                         target, level);
      path.set(level, pred);
      if (level <= 0) {
        return path;
      }
      unsigned int level_ = level - 1;
      level = level_;
      _loop_curr = bsl::move(pred);
    }
  }

  template <typename T1, typename T2>
  static void link_at_level(const bsl::shared_ptr<SkipNode<T1, T2>> &pred,
                            const bsl::shared_ptr<SkipNode<T1, T2>> &new_node,
                            unsigned int level) {
    bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>> oldNext = ptr_to_opt(
        stm::readTVar<bsl::shared_ptr<SkipNode<T1, T2>>>(pred->forward[level]));
    stm::writeTVar<bsl::shared_ptr<SkipNode<T1, T2>>>(
        pred->forward[level],
        opt_to_ptr(
            bsl::make_optional<bsl::shared_ptr<SkipNode<T1, T2>>>(new_node)));
    stm::writeTVar<bsl::shared_ptr<SkipNode<T1, T2>>>(new_node->forward[level],
                                                      opt_to_ptr(oldNext));
  }

  template <typename T1, typename T2>
  static void link_node_aux(
      const SkipPath<T1, T2> &path, const bsl::shared_ptr<SkipNode<T1, T2>> &,
      const bsl::shared_ptr<SkipNode<T1, T2>> &new_node, unsigned int level) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    while (true) {
      bsl::shared_ptr<SkipNode<T1, T2>> pred = path.get(level);
      SkipList<int, int>::template link_at_level<T1, T2>(bsl::move(pred),
                                                         new_node, level);
      if (level <= 0) {
        return;
      }
      unsigned int level_ = level - 1;
      level = level_;
    }
  }

  template <typename T1, typename T2>
  static void extend_path_aux(const SkipPath<T1, T2> &path,
                              const bsl::shared_ptr<SkipNode<T1, T2>> &head,
                              unsigned int level, unsigned int maxLevel) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    while (true) {
      if (level <= 0) {
        path.set(0u, head);
        return;
      }
      unsigned int level_ = level - 1;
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
                          const bsl::shared_ptr<SkipNode<T1, T2>> &head,
                          unsigned int needed, unsigned int currentMax) {
    if (needed <= ((currentMax + 1))) {
      return;
    }
    SkipList<int, int>::template extend_path_aux<T1, T2>(
        path, head, (needed - 1u > needed ? 0 : needed - 1u), currentMax + 1u);
  }

  template <typename T1, typename T2>
  static void link_node(const SkipPath<T1, T2> &path,
                        const bsl::shared_ptr<SkipNode<T1, T2>> &head,
                        const bsl::shared_ptr<SkipNode<T1, T2>> &new_node) {
    unsigned int lvl = new_node->level;
    SkipList<int, int>::template link_node_aux<T1, T2>(path, head, new_node,
                                                       lvl);
  }

  template <typename T1, typename T2>
  static void unlink_at_level(const bsl::shared_ptr<SkipNode<T1, T2>> &pred,
                              const bsl::shared_ptr<SkipNode<T1, T2>> &target,
                              unsigned int level) {
    bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>> targetNext =
        ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<T1, T2>>>(
            target->forward[level]));
    stm::writeTVar<bsl::shared_ptr<SkipNode<T1, T2>>>(pred->forward[level],
                                                      opt_to_ptr(targetNext));
  }

  template <typename T1, typename T2>
  static void unlink_node_aux(const SkipPath<T1, T2> &path,
                              const bsl::shared_ptr<SkipNode<T1, T2>> &target,
                              unsigned int level) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    while (true) {
      bsl::shared_ptr<SkipNode<T1, T2>> pred = path.get(level);
      SkipList<int, int>::template unlink_at_level<T1, T2>(bsl::move(pred),
                                                           target, level);
      if (level <= 0) {
        return;
      }
      unsigned int level_ = level - 1;
      level = level_;
    }
  }

  template <typename T1, typename T2>
  static void unlink_node(const SkipPath<T1, T2> &path,
                          const bsl::shared_ptr<SkipNode<T1, T2>> &target) {
    unsigned int lvl = target->level;
    SkipList<int, int>::template unlink_node_aux<T1, T2>(path, target, lvl);
  }

  template <typename T1, typename T2, typename F0, typename F1>
  static bool find_key_aux(F0 &&lt_k, F1 &&eq_k,
                           const bsl::shared_ptr<SkipNode<T1, T2>> &curr,
                           const T1 &target, unsigned int level) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    bsl::shared_ptr<SkipNode<T1, T2>> _loop_curr = curr;
    while (true) {
      bsl::shared_ptr<SkipNode<T1, T2>> pred =
          SkipList<int, int>::template find_pred<T1, T2>(lt_k, _loop_curr,
                                                         target, level);
      if (level <= 0) {
        bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>> nextOpt =
            ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<T1, T2>>>(
                pred->forward[0u]));
        if (nextOpt.has_value()) {
          const bsl::shared_ptr<SkipNode<T1, T2>> &node = *nextOpt;
          return eq_k(node->key, target);
        } else {
          return false;
        }
      } else {
        unsigned int level_ = level - 1;
        level = level_;
        _loop_curr = bsl::move(pred);
      }
    }
  }

  template <typename T1, typename T2>
  static unsigned int
  length_aux(unsigned int fuel,
             const bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>> &node,
             unsigned int acc) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>> _loop_node = node;
    while (true) {
      if (fuel <= 0) {
        return acc;
      }
      unsigned int fuel_ = fuel - 1;
      if (_loop_node.has_value()) {
        const bsl::shared_ptr<SkipNode<T1, T2>> &n = *_loop_node;
        bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>> nextOpt = ptr_to_opt(
            stm::readTVar<bsl::shared_ptr<SkipNode<T1, T2>>>(n->forward[0u]));
        acc = (acc + 1);
        _loop_node = bsl::move(nextOpt);
        fuel = fuel_;
      } else {
        return acc;
      }
    }
  }

  template <typename T1, typename T2>
  static bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>>
  find_last_aux(unsigned int fuel,
                const bsl::shared_ptr<SkipNode<T1, T2>> &curr) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    bsl::shared_ptr<SkipNode<T1, T2>> _loop_curr = curr;
    while (true) {
      if (fuel <= 0) {
        return bsl::make_optional<bsl::shared_ptr<SkipNode<T1, T2>>>(_loop_curr);
      }
      unsigned int fuel_ = fuel - 1;
      bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>> nextOpt =
          ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<T1, T2>>>(
              _loop_curr->forward[0u]));
      if (nextOpt.has_value()) {
        const bsl::shared_ptr<SkipNode<T1, T2>> &next0 = *nextOpt;
        _loop_curr = next0;
        fuel = fuel_;
      } else {
        return bsl::make_optional<bsl::shared_ptr<SkipNode<T1, T2>>>(_loop_curr);
      }
    }
  }

  template <typename T1, typename T2>
  static void
  unlink_first_from_head(const bsl::shared_ptr<SkipNode<T1, T2>> &head,
                         const bsl::shared_ptr<SkipNode<T1, T2>> &node,
                         unsigned int lvl) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    while (true) {
      bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>> nodeNext = ptr_to_opt(
          stm::readTVar<bsl::shared_ptr<SkipNode<T1, T2>>>(node->forward[lvl]));
      stm::writeTVar<bsl::shared_ptr<SkipNode<T1, T2>>>(head->forward[lvl],
                                                        opt_to_ptr(nodeNext));
      if (lvl <= 0) {
        return;
      }
      unsigned int lvl_ = lvl - 1;
      lvl = lvl_;
    }
  }

  template <typename T1, typename T2>
  static void
  unlink_node_at_all_levels(const bsl::shared_ptr<SkipNode<T1, T2>> &head,
                            const bsl::shared_ptr<SkipNode<T1, T2>> &node,
                            unsigned int lvl) {
    SkipList<int, int>::template unlink_first_from_head<T1, T2>(head, node,
                                                                lvl);
  }

  template <typename T1, typename T2>
  static unsigned int
  remove_all_aux(unsigned int fuel,
                 const bsl::shared_ptr<SkipNode<T1, T2>> &head,
                 unsigned int acc) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    while (true) {
      if (fuel <= 0) {
        return acc;
      }
      unsigned int fuel_ = fuel - 1;
      bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>> firstOpt = ptr_to_opt(
          stm::readTVar<bsl::shared_ptr<SkipNode<T1, T2>>>(head->forward[0u]));
      if (firstOpt.has_value()) {
        const bsl::shared_ptr<SkipNode<T1, T2>> &node = *firstOpt;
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
  static bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>>
  next(const bsl::shared_ptr<SkipNode<T1, T2>> &pair) {
    return ptr_to_opt(
        stm::readTVar<bsl::shared_ptr<SkipNode<T1, T2>>>(pair->forward[0u]));
  }

  template <typename T1, typename T2, typename F0>
  static bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>>
  find_prev_aux(F0 &&eq_k, unsigned int fuel,
                const bsl::shared_ptr<SkipNode<T1, T2>> &curr,
                const bsl::shared_ptr<SkipNode<T1, T2>> &, const T1 &target) {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    bsl::shared_ptr<SkipNode<T1, T2>> _loop_curr = curr;
    while (true) {
      if (fuel <= 0) {
        return bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>>();
      }
      unsigned int fuel_ = fuel - 1;
      bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>> nextOpt =
          ptr_to_opt(stm::readTVar<bsl::shared_ptr<SkipNode<T1, T2>>>(
              _loop_curr->forward[0u]));
      if (nextOpt.has_value()) {
        const bsl::shared_ptr<SkipNode<T1, T2>> &next0 = *nextOpt;
        if (eq_k(next0->key, target)) {
          return bsl::make_optional<bsl::shared_ptr<SkipNode<T1, T2>>>(
              _loop_curr);
        }
        bsl::shared_ptr<SkipNode<T1, T2>> _next_curr = next0;
        fuel = fuel_;
        _loop_curr = bsl::move(_next_curr);
      } else {
        return bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>>();
      }
    }
  }

  template <typename T1, typename T2>
  static T1 key(const bsl::shared_ptr<SkipNode<T1, T2>> &pair) {
    return pair->key;
  }

  template <typename T1, typename T2>
  static T2 data(const bsl::shared_ptr<SkipNode<T1, T2>> &pair) {
    return stm::readTVar<T2>(pair->value);
  }

  static constexpr unsigned int e_success = 0u;
  static constexpr unsigned int e_not_found = 1u;
  static constexpr unsigned int e_duplicate = 2u;
  static constexpr unsigned int e_invalid = 3u;

  template <typename T1, typename T2>
  static bsl::pair<unsigned int,
                   bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>>>
  bde_next(const bsl::shared_ptr<SkipNode<T1, T2>> &pair) {
    bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>> nextOpt =
        SkipList<int, int>::template next<T1, T2>(pair);
    if (nextOpt.has_value()) {
      const bsl::shared_ptr<SkipNode<T1, T2>> &node = *nextOpt;
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>>>(
          SkipList<int, int>::e_success,
          bsl::make_optional<bsl::shared_ptr<SkipNode<T1, T2>>>(node));
    } else {
      return bsl::pair<unsigned int,
                       bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>>>(
          SkipList<int, int>::e_not_found,
          bsl::optional<bsl::shared_ptr<SkipNode<T1, T2>>>());
    }
  }

  template <typename T1, typename T2>
  static SkipList<T1, T2> create(const T1 &dummyKey, const T2 &dummyVal) {
    auto _once1 = 16u;
    bsl::shared_ptr<SkipNode<T1, T2>> headNode = SkipNode<T1, T2>::create(
        dummyKey, dummyVal, (_once1 - 1u > _once1 ? 0 : _once1 - 1u));
    stm::TVar<unsigned int> lvlTV = stm::newTVar<unsigned int>(0u);
    stm::TVar<unsigned int> lenTV = stm::newTVar<unsigned int>(0u);
    return SkipList<T1, T2>{bsl::move(headNode), 16u, bsl::move(lvlTV),
                            bsl::move(lenTV)};
  }

  template <typename T1, typename T2>
  static SkipList<T1, T2> create_io(const T1 &dummyKey, const T2 &dummyVal) {
    return stm::atomically([&] {
      return SkipList<int, int>::template create<T1, T2>(dummyKey, dummyVal);
    });
  }
};
