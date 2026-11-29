#include "itree_reified.h"

/// Pass-through: takes a reified itree and returns it unchanged.
std::shared_ptr<ITree<std::monostate>>
ITreeReified::run_tree(std::shared_ptr<ITree<std::monostate>> t) {
  return t;
}

/// Sequence two reified itrees.
std::shared_ptr<ITree<std::monostate>>
ITreeReified::sequence_trees(std::shared_ptr<ITree<std::monostate>> t1,
                             const std::shared_ptr<ITree<std::monostate>> &t2) {
  return itree_bind(std::move(t1), [=, t2 = t2](std::monostate) { return t2; });
}

/// Direct mode (no itree params) should be unchanged.
std::shared_ptr<ITree<std::monostate>> ITreeReified::test_direct() {
  auto _once3 = []() -> std::shared_ptr<ITree<std::monostate>> {
    std::cout << std::string("direct1") << '\n';
    return ITree<std::monostate>::ret(std::monostate{});
  }();
  auto _once4 = [](std::monostate) {
    auto _once1 = []() -> std::shared_ptr<ITree<std::monostate>> {
      std::cout << std::string("direct2") << '\n';
      return ITree<std::monostate>::ret(std::monostate{});
    }();
    auto _once2 = [](std::monostate) {
      return ITree<std::monostate>::ret(std::monostate{});
    };
    return itree_bind(std::move(_once1), std::move(_once2));
  };
  return itree_bind(std::move(_once3), std::move(_once4));
}

/// A simple tree to instrument.
std::shared_ptr<ITree<std::monostate>> ITreeReified::greet() {
  auto _once1 = []() -> std::shared_ptr<ITree<std::monostate>> {
    std::cout << std::string("Hello!") << '\n';
    return ITree<std::monostate>::ret(std::monostate{});
  }();
  auto _once2 = [](std::monostate) {
    return ITree<std::monostate>::ret(std::monostate{});
  };
  return itree_bind(std::move(_once1), std::move(_once2));
}

/// Apply with_logging to greet, producing itree (ioE +' ioE) unit.
std::shared_ptr<ITree<std::monostate>> ITreeReified::test_logging() {
  return with_logging<std::monostate>(greet());
}

/// ---- Main (auto-wrapper) ----
std::shared_ptr<ITree<std::monostate>> ITreeReified::main() {
  auto _once7 = []() -> std::shared_ptr<ITree<std::monostate>> {
    std::cout << std::string("=== Starting ===") << '\n';
    return ITree<std::monostate>::ret(std::monostate{});
  }();
  auto _once8 = [](std::monostate) {
    auto _once5 = run_tree([]() -> std::shared_ptr<ITree<std::monostate>> {
      std::cout << std::string("Hello from reified mode!") << '\n';
      return ITree<std::monostate>::ret(std::monostate{});
    }());
    auto _once6 = [](std::monostate) {
      auto _once3 =
          sequence_trees(
              []() -> std::shared_ptr<ITree<std::monostate>> {
                std::cout << std::string("First") << '\n';
                return ITree<std::monostate>::ret(std::monostate{});
              }(),
              []() -> std::shared_ptr<ITree<std::monostate>> {
                std::cout << std::string("Second") << '\n';
                return ITree<std::monostate>::ret(std::monostate{});
              }());
      auto _once4 = [](std::monostate) {
        auto _once1 = []() -> std::shared_ptr<ITree<std::monostate>> {
          std::cout << std::string("=== Done ===") << '\n';
          return ITree<std::monostate>::ret(std::monostate{});
        }();
        auto _once2 = [](std::monostate) {
          return ITree<std::monostate>::ret(std::monostate{});
        };
        return itree_bind(std::move(_once1), std::move(_once2));
      };
      return itree_bind(std::move(_once3), std::move(_once4));
    };
    return itree_bind(std::move(_once5), std::move(_once6));
  };
  return itree_bind(std::move(_once7), std::move(_once8));
}

int main() {
  ITreeReified::main()->run();
  return 0;
}
