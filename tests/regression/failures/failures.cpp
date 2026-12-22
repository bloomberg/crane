#include "failures.h"

void FailuresTest::copy_lines() {
  {
    auto f = [](std::monostate) {
      std::string line0;
      std::optional<std::string> line = std::getline(std::cin,
                                                     line0)
          ? std::optional<std::string>(std::move(line0))
          : std::optional<std::string>();
      if (line.has_value()) {
        const std::string &s = *line;
        std::cout << s << '\n';
        return Sum<std::monostate, std::monostate>::inl(std::monostate{});
      }
      return Sum<std::monostate, std::monostate>::inr(std::monostate{});
    };
    auto tt1 = std::monostate{};
    itree_iter(std::move(f), std::move(tt1));
  }
}

bool FailuresTest::show(const std::string &path) {
  std::string contents0;
  bool whole = false;
  {
    std::error_code ec;
    std::ifstream file(path, std::ios::binary);
    if (file && !std::filesystem::is_directory(path, ec)) {
      while (file && contents0.size() <= 16777211) {
        std::size_t size = contents0.size();
        contents0.resize(size + 65536);
        file.read(contents0.data() + size, 65536);
        contents0.resize(size + static_cast<std::size_t>(file.gcount()));
      }
      whole = !file.bad() && contents0.size() <= 16777211;
    }
  }
  std::optional<std::string> contents =
      whole ? std::optional<std::string>(std::move(contents0))
            : std::optional<std::string>();
  if (contents.has_value()) {
    const std::string &s = *contents;
    std::cout << s;
    return true;
  }
  std::cout << "cannot read it" << '\n';
  return false;
}

bool FailuresTest::save(const std::string &path, const std::string &s) {
  std::ofstream file(path, std::ios::binary);
  file << s;
  file.close();
  bool saved = !file.fail();
  if (saved) {
    std::string contents;
    bool whole = false;
    {
      std::error_code ec;
      std::ifstream file0(path, std::ios::binary);
      if (file0 && !std::filesystem::is_directory(path, ec)) {
        while (file0 && contents.size() <= 16777211) {
          std::size_t size = contents.size();
          contents.resize(size + 65536);
          file0.read(contents.data() + size, 65536);
          contents.resize(size + static_cast<std::size_t>(file0.gcount()));
        }
        whole = !file0.bad() && contents.size() <= 16777211;
      }
    }
    std::optional<std::string> seen =
        whole ? std::optional<std::string>(std::move(contents))
              : std::optional<std::string>();
    if (seen.has_value()) {
      const std::string &t = *seen;
      switch (static_cast<Comparison>(
                  ((std::string_view{s}) < (std::string_view{t})) +
                  2 * ((std::string_view{s}) > (std::string_view{t})))) {
      case Comparison::EQ: {
        return true;
      }
      default: {
        return false;
      }
      }
    } else {
      return false;
    }
  } else {
    return false;
  }
}

std::optional<std::string> FailuresTest::read_it(const std::string &path) {
  std::string contents;
  bool whole = false;
  {
    std::error_code ec;
    std::ifstream file(path, std::ios::binary);
    if (file && !std::filesystem::is_directory(path, ec)) {
      while (file && contents.size() <= 16777211) {
        std::size_t size = contents.size();
        contents.resize(size + 65536);
        file.read(contents.data() + size, 65536);
        contents.resize(size + static_cast<std::size_t>(file.gcount()));
      }
      whole = !file.bad() && contents.size() <= 16777211;
    }
  }
  return whole ? std::optional<std::string>(std::move(contents))
               : std::optional<std::string>();
}

std::optional<int64_t> FailuresTest::length_of(const std::string &path) {
  std::string contents;
  bool whole = false;
  {
    std::error_code ec;
    std::ifstream file(path, std::ios::binary);
    if (file && !std::filesystem::is_directory(path, ec)) {
      while (file && contents.size() <= 16777211) {
        std::size_t size = contents.size();
        contents.resize(size + 65536);
        file.read(contents.data() + size, 65536);
        contents.resize(size + static_cast<std::size_t>(file.gcount()));
      }
      whole = !file.bad() && contents.size() <= 16777211;
    }
  }
  std::optional<std::string> s =
      whole ? std::optional<std::string>(std::move(contents))
            : std::optional<std::string>();
  return Datatypes::option_map<std::string, int64_t>(
      [](std::string _x0) -> int64_t {
        return static_cast<int64_t>(std::string_view{_x0}.size());
      },
      s);
}

bool FailuresTest::write_it(const std::string &path, const std::string &s) {
  std::ofstream file(path, std::ios::binary);
  file << s;
  file.close();
  return !file.fail();
}

bool FailuresTest::append_it(const std::string &path, const std::string &s) {
  std::ofstream file(path, std::ios::binary | std::ios::app);
  file << s;
  file.close();
  return !file.fail();
}

bool FailuresTest::remove_it(const std::string &path) {
  std::error_code ec;
  return std::filesystem::remove(path, ec);
}

std::optional<uint64_t> FailuresTest::how_many(const std::string &path) {
  auto entries = List<std::string>::nil();
  bool whole = false;
  {
    std::error_code ec;
    std::size_t count = 0;
    std::filesystem::directory_iterator entry(path, ec);
    while (!ec && entry != std::filesystem::directory_iterator() &&
           count < 65536) {
      entries = List<std::string>::cons(entry->path().filename().string(),
                                        std::move(entries));
      entry.increment(ec);
      ++count;
    }
    whole = !ec && entry == std::filesystem::directory_iterator();
  }
  std::optional<List<std::string>> l =
      whole ? std::optional<List<std::string>>(std::move(entries))
            : std::optional<List<std::string>>();
  return Datatypes::option_map<List<std::string>, uint64_t>(
      [](const List<std::string> &_x) { return _x.length(); },
      l);
}

std::optional<std::string> FailuresTest::here() {
  std::error_code ec;
  auto dir = std::filesystem::current_path(ec);
  return !ec ? std::optional<std::string>(dir.string())
             : std::optional<std::string>();
}

std::optional<std::string> FailuresTest::find_it(const std::string &path) {
  std::error_code ec;
  auto resolved = std::filesystem::canonical(path, ec);
  return !ec ? std::optional<std::string>(resolved.string())
             : std::optional<std::string>();
}

std::optional<std::string> FailuresTest::from_here(const std::string &path) {
  std::error_code ec;
  auto whole = std::filesystem::absolute(path, ec);
  auto resolved =
      ec ? std::filesystem::path() : std::filesystem::relative(whole, ec);
  return !ec ? std::optional<std::string>(resolved.string())
             : std::optional<std::string>();
}

std::optional<std::string> FailuresTest::from_root(const std::string &path) {
  std::error_code ec;
  auto resolved = std::filesystem::absolute(path, ec);
  return !ec ? std::optional<std::string>(resolved.string())
             : std::optional<std::string>();
}

bool FailuresTest::set_it(const std::string &name, const std::string &value) {
  return setenv(name.c_str(), value.c_str(), 1) == 0;
}

bool FailuresTest::unset_it(const std::string &name) {
  return unsetenv(name.c_str()) == 0;
}

std::optional<std::string> FailuresTest::new_file(const std::string &prefix) {
  std::string name = std::filesystem::path(prefix).filename().string();
  if (name.empty() || name == "." || name == "..") {
    name = "tmp";
  }
  std::error_code ec;
  auto base = std::filesystem::temp_directory_path(ec);
  bool failed = ec.value() != 0;
  std::random_device random;
  std::string dir;
  bool made = false;
  while (!made && !failed) {
    dir =
        (base /
         (name + std::to_string(random()) + std::to_string(random())))
            .string();
    made = ::mkdir(dir.c_str(), 0700) == 0;
    failed = !made && errno != EEXIST;
  }
  std::string file = dir + "/" + name;
  if (made) {
    int fd = ::open(file.c_str(), O_CREAT | O_EXCL | O_RDWR, 0600);
    made = fd >= 0;
    if (made) {
      ::close(fd);
    } else {
      ::rmdir(dir.c_str());
    }
  }
  return made ? std::optional<std::string>(file) : std::optional<std::string>();
}

std::optional<std::string> FailuresTest::new_folder(const std::string &prefix) {
  std::string name = std::filesystem::path(prefix).filename().string();
  if (name.empty() || name == "." || name == "..") {
    name = "tmp";
  }
  std::error_code ec;
  auto base = std::filesystem::temp_directory_path(ec);
  bool failed = ec.value() != 0;
  std::random_device random;
  std::string dir;
  bool made = false;
  while (!made && !failed) {
    dir =
        (base /
         (name + std::to_string(random()) + std::to_string(random())))
            .string();
    made = ::mkdir(dir.c_str(), 0700) == 0;
    failed = !made && errno != EEXIST;
  }
  return made ? std::optional<std::string>(dir) : std::optional<std::string>();
}

void FailuresTest::careless(const std::string &path) {
  std::string line;
  std::optional<std::string> _x =
      std::getline(std::cin, line) ? std::optional<std::string>(std::move(line))
                                   : std::optional<std::string>();
  std::ofstream file(path, std::ios::binary);
  file << "x";
  file.close();
  bool _x0 = !file.fail();
  std::ofstream file0(path, std::ios::binary | std::ios::app);
  file0 << "y";
  file0.close();
  bool _x1 = !file0.fail();
  std::string contents;
  bool whole = false;
  {
    std::error_code ec;
    std::ifstream file1(path, std::ios::binary);
    if (file1 && !std::filesystem::is_directory(path, ec)) {
      while (file1 && contents.size() <= 16777211) {
        std::size_t size = contents.size();
        contents.resize(size + 65536);
        file1.read(contents.data() + size, 65536);
        contents.resize(size + static_cast<std::size_t>(file1.gcount()));
      }
      whole = !file1.bad() && contents.size() <= 16777211;
    }
  }
  std::optional<std::string> _x2 =
      whole ? std::optional<std::string>(std::move(contents))
            : std::optional<std::string>();
  std::error_code ec0;
  bool _x3 = std::filesystem::remove(path, ec0);
}
