#include "mapping_statements.h"

uint64_t MappingStatements::declared(bool c, uint64_t x, uint64_t y) {
  uint64_t sum;
  auto sum0 = y + x;
  if (c) {
    sum = sum0 + x;
  } else {
    auto file = sum0;
    sum = std::move(file);
  }
  return sum + sum;
}

uint64_t MappingStatements::returned(bool x, uint64_t x0, uint64_t x1) {
  auto sum = x1 + x0;
  if (x) {
    return sum + x0;
  }
  auto file = sum;
  return file;
}

uint64_t MappingStatements::nested(bool c, uint64_t sum, uint64_t file) {
  uint64_t add1 = sum + 1;
  uint64_t mul1 = file * 2;
  uint64_t S1 = [&]() -> uint64_t {
    auto sum0 = mul1 + add1;
    if (c) {
      return sum0 + add1;
    }
    auto file0 = sum0;
    return file0;
  }() + 1;
  if (sum > 100) {
    throw std::out_of_range("too large");
  }
  uint64_t checked1 = sum;
  return S1 + checked1;
}

uint64_t MappingStatements::twice(uint64_t n) {
  if (n > 100) {
    throw std::out_of_range("too large");
  }
  uint64_t a = n;
  uint64_t add1 = n + 1;
  if (add1 > 100) {
    throw std::out_of_range("too large");
  }
  uint64_t b = add1;
  return a * b;
}

uint64_t MappingStatements::in_match(uint64_t n) {
  uint64_t m;
  if (n == 0) {
    m = 7;
  } else {
    uint64_t k = n - 1;
    auto value = true;
    auto sum = k + k;
    if (value) {
      m = sum + k;
    } else {
      auto file = sum;
      m = std::move(file);
    }
  }
  return m + m;
}

std::string MappingStatements::round_trip(const std::string &dir,
                                          const std::string &file) {
  std::string path = (dir + file).substr(0, 16777211);
  {
    std::ofstream file0(path);
    file0 << "one";
  }
  {
    std::ofstream file1(path, std::ios::app);
    file1 << " two";
  }
  std::string contents;
  {
    std::ifstream file2(path);
    if (file2) {
      contents.assign(std::istreambuf_iterator<char>(file2),
                      std::istreambuf_iterator<char>());
    } else {
      std::cerr << "Failed to open file " << path << '\n';
    }
  }
  std::error_code ec0;
  bool ec = std::filesystem::exists(path, ec0);
  std::error_code ec1;
  std::filesystem::remove(path, ec1);
  std::error_code ec2;
  bool gone = std::filesystem::exists(path, ec2);
  return [&]() -> std::string {
    if (ec) {
      if (gone) {
        return "still there";
      }
      return contents;
    }
    return "missing";
  }();
}

void MappingStatements::echo(const std::string &path) {
  std::string _x;
  {
    std::ifstream file(path);
    if (file) {
      _x.assign(std::istreambuf_iterator<char>(file),
                std::istreambuf_iterator<char>());
    } else {
      std::cerr << "Failed to open file " << path << '\n';
    }
  }
  std::error_code ec;
  bool _x0 = std::filesystem::exists(path, ec);
  std::string cat1 = (path + "x").substr(0, 16777211);
  std::string s;
  {
    std::ifstream file0(cat1);
    if (file0) {
      s.assign(std::istreambuf_iterator<char>(file0),
               std::istreambuf_iterator<char>());
    } else {
      std::cerr << "Failed to open file " << cat1 << '\n';
    }
  }
  std::cout << s << '\n';
}

std::optional<std::string>
MappingStatements::find_env(const std::string &name) {
  auto value = std::getenv(name.c_str());
  return value ? std::optional<std::string>(value)
               : std::optional<std::string>();
}

List<std::string> MappingStatements::listed(const std::string &d) {
  std::error_code ec;
  std::filesystem::create_directories((d + "/sub").substr(0, 16777211), ec);
  bool ok = !ec;
  List<std::string> entries = List<std::string>::nil();
  {
    std::error_code ec0;
    std::size_t count = 0;
    std::filesystem::directory_iterator entry(d, ec0);
    while (!ec0 && entry != std::filesystem::directory_iterator() &&
           count < 65536) {
      entries = List<std::string>::cons(entry->path().filename().string(),
                                        std::move(entries));
      entry.increment(ec0);
      ++count;
    }
  }
  std::error_code ec1;
  std::filesystem::remove_all((d + "/sub").substr(0, 16777211), ec1);
  bool gone = !ec1;
  return [&]() -> List<std::string> {
    if (ok) {
      if (gone) {
        return entries;
      }
      return List<std::string>::nil();
    }
    return List<std::string>::nil();
  }();
}

std::string MappingStatements::resolve(const std::string &p) {
  std::error_code ec;
  bool dir = std::filesystem::is_directory(p, ec);
  if (dir) {
    std::error_code ec0;
    auto resolved = std::filesystem::canonical(p, ec0);
    return ec0 ? std::string() : resolved.string();
  }
  return "none";
}

std::string MappingStatements::viewed(const std::string &path) {
  switch (static_cast<Comparison>(
              ((std::string_view{path}) < std::string_view("")) +
              2 * ((std::string_view{path}) > std::string_view("")))) {
  case Comparison::EQ: {
    return "empty";
  }
  default: {
    std::string contents;
    {
      std::ifstream file(path);
      if (file) {
        contents.assign(std::istreambuf_iterator<char>(file),
                        std::istreambuf_iterator<char>());
      } else {
        std::cerr << "Failed to open file " << path << '\n';
      }
    }
    return contents;
  }
  }
}

void MappingStatements::twice_viewed(const std::string &path) {
  std::string a = viewed((path + ".a").substr(0, 16777211));
  std::string b = viewed(path);
  std::string cat1 = (a + b).substr(0, 16777211);
  {
    std::ofstream file(path);
    file << cat1;
  }
}

std::optional<std::string>
MappingStatements::event_env(const std::string &name) {
  auto value = std::getenv(name.c_str());
  return value ? std::optional<std::string>(value)
               : std::optional<std::string>();
}

bool MappingStatements::event_exists(const std::string &path) {
  std::error_code ec;
  return std::filesystem::exists(path, ec);
}

void MappingStatements::event_write(const std::string &path) {
  {
    std::ofstream file(path);
    file << path;
  }
}
