#include "effect_models.h"

void EffectModels::parrot() {
  {
    auto f = [](std::monostate) {
      std::string line;
      std::getline(std::cin, line);
      if (static_cast<int64_t>(std::string_view{line}.size()) == INT64_C(0)) {
        return Sum<std::monostate, std::monostate>::inr(std::monostate{});
      }
      std::cout << line << '\n';
      return Sum<std::monostate, std::monostate>::inl(std::monostate{});
    };
    auto tt1 = std::monostate{};
    itree_iter(std::move(f), std::move(tt1));
  }
}

int64_t EffectModels::wait_until(int64_t deadline) {
  auto f = [=](std::monostate) {
    int64_t t = static_cast<int64_t>(
        std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now().time_since_epoch())
            .count());
    if (deadline <= t) {
      return Sum<std::monostate, int64_t>::inr(t);
    }
    std::this_thread::sleep_for(std::chrono::milliseconds(INT64_C(10)));
    return Sum<std::monostate, int64_t>::inl(std::monostate{});
  };
  auto tt1 = std::monostate{};
  return itree_iter(std::move(f), std::move(tt1));
}

std::optional<std::string> EffectModels::home_as(const std::string &value) {
  return with_env<std::optional<std::string>>(
      "CRANE_HOME", value, [](std::monostate) {
        auto value0 = std::getenv(std::string("CRANE_HOME").c_str());
        std::optional<std::string> result =
            value0 ? std::optional<std::string>(value0)
                   : std::optional<std::string>();
        return result;
      });
}

bool EffectModels::scratch(const std::string &content) {
  std::string dir;
  {
    std::string name =
        std::filesystem::path(std::string("crane")).filename().string();
    if (name.empty() || name == "." || name == "..") {
      name = "tmp";
    }
    auto base = std::filesystem::temp_directory_path();
    std::random_device random;
    auto made = false;
    while (!made) {
      dir =
          (base /
           (name + std::to_string(random()) +
            std::to_string(random())))
              .string();
      made = ::mkdir(dir.c_str(), 0700) == 0;
      if (!made && errno != EEXIST) {
        throw std::runtime_error("crane: failed to create temporary directory");
      }
    }
  }
  {
    std::ofstream
    file((dir +
          (std::string("/") + std::string("note")).substr(0, 16777211))
             .substr(0, 16777211));
    file << content;
  }
  std::error_code ec;
  bool there = std::filesystem::exists(
      (dir +
       (std::string("/") + std::string("note")).substr(0, 16777211))
          .substr(0, 16777211),
      ec);
  std::error_code ec0;
  std::filesystem::remove_all(dir, ec0);
  bool _x0 = !ec0;
  return there;
}
