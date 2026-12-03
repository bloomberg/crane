#include "itree_reified.h"

std::shared_ptr<ITree<std::monostate>>
ITreeReified::run_tree(std::shared_ptr<ITree<std::monostate>> t) {
  return t;
}

std::shared_ptr<ITree<std::monostate>>
ITreeReified::sequence_trees(std::shared_ptr<ITree<std::monostate>> t1,
                             const std::shared_ptr<ITree<std::monostate>> &t2) {
  return itree_bind(std::move(t1), [=, t2 = t2](std::monostate) { return t2; });
}

std::shared_ptr<ITree<std::monostate>> ITreeReified::test_direct() {
  auto f2 = []() -> std::shared_ptr<ITree<std::monostate>> {
    std::cout << std::string("direct1") << '\n';
    return ITree<std::monostate>::ret(std::monostate{});
  }();
  auto f3 = [](std::monostate) {
    auto f = []() -> std::shared_ptr<ITree<std::monostate>> {
      std::cout << std::string("direct2") << '\n';
      return ITree<std::monostate>::ret(std::monostate{});
    }();
    auto f1 = [](std::monostate) {
      return ITree<std::monostate>::ret(std::monostate{});
    };
    return itree_bind(std::move(f), std::move(f1));
  };
  return itree_bind(std::move(f2), std::move(f3));
}

std::shared_ptr<ITree<std::monostate>> ITreeReified::greet() {
  auto f = []() -> std::shared_ptr<ITree<std::monostate>> {
    std::cout << std::string("Hello!") << '\n';
    return ITree<std::monostate>::ret(std::monostate{});
  }();
  auto f1 = [](std::monostate) {
    return ITree<std::monostate>::ret(std::monostate{});
  };
  return itree_bind(std::move(f), std::move(f1));
}

std::shared_ptr<ITree<std::monostate>> ITreeReified::test_logging() {
  return with_logging<std::monostate>(greet());
}

std::shared_ptr<ITree<std::monostate>> ITreeReified::main() {
  auto f4 = []() -> std::shared_ptr<ITree<std::monostate>> {
    std::cout << std::string("=== Starting ===") << '\n';
    return ITree<std::monostate>::ret(std::monostate{});
  }();
  auto f5 = [](std::monostate) {
    auto run_tree1 = run_tree([]() -> std::shared_ptr<ITree<std::monostate>> {
      std::cout << std::string("Hello from reified mode!") << '\n';
      return ITree<std::monostate>::ret(std::monostate{});
    }());
    auto f3 = [](std::monostate) {
      auto sequence_trees1 =
          sequence_trees(
              []() -> std::shared_ptr<ITree<std::monostate>> {
                std::cout << std::string("First") << '\n';
                return ITree<std::monostate>::ret(std::monostate{});
              }(),
              []() -> std::shared_ptr<ITree<std::monostate>> {
                std::cout << std::string("Second") << '\n';
                return ITree<std::monostate>::ret(std::monostate{});
              }());
      auto f2 = [](std::monostate) {
        auto f = []() -> std::shared_ptr<ITree<std::monostate>> {
          std::cout << std::string("=== Done ===") << '\n';
          return ITree<std::monostate>::ret(std::monostate{});
        }();
        auto f1 = [](std::monostate) {
          return ITree<std::monostate>::ret(std::monostate{});
        };
        return itree_bind(std::move(f), std::move(f1));
      };
      return itree_bind(std::move(sequence_trees1), std::move(f2));
    };
    return itree_bind(std::move(run_tree1), std::move(f3));
  };
  return itree_bind(std::move(f4), std::move(f5));
}

int main() {
  ITreeReified::main()->run();
  return 0;
}
