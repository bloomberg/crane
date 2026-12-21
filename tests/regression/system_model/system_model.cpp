#include "system_model.h"

void SystemModelTest::add_header() {
  List<std::string> arguments = List<std::string>::nil();
  std::size_t count = crane::arguments.size();
  while (count > 1) {
    --count;
    arguments = List<std::string>::cons(crane::arguments.at(count),
                                        std::move(arguments));
  }
  if (std::holds_alternative<List<std::string>::Nil>(arguments.v())) {
    std::cout << "usage: path header" << '\n';
  } else {
    const auto &[path, l] = std::get<List<std::string>::Cons>(arguments.v());
    if (std::holds_alternative<List<std::string>::Nil>(l->v())) {
      std::cout << "usage: path header" << '\n';
    } else {
      const auto &[header, l0] = std::get<List<std::string>::Cons>(l->v());
      if (std::holds_alternative<List<std::string>::Nil>(l0->v())) {
        bool added = FileDefs::insert_into_file(path, INT64_C(0), header);
        std::cout << [&]() -> std::string {
          if (added) {
            return "added";
          }
          return "no such file";
        }() << '\n';
      } else {
        std::cout << "usage: path header" << '\n';
      }
    }
  }
}

int64_t SystemModelTest::slow_echo(int64_t delay) {
  std::string line;
  std::getline(std::cin, line);
  std::this_thread::sleep_for(std::chrono::milliseconds(delay));
  std::cout << line << '\n';
  return static_cast<int64_t>(
      std::chrono::duration_cast<std::chrono::milliseconds>(
          std::chrono::steady_clock::now().time_since_epoch())
          .count());
}

std::string FileDefs::read_bytes_at(const std::shared_ptr<std::fstream> &f,
                                    int64_t n, int64_t count) {
  f->clear();
  int64_t here = std::max<int64_t>(0, f->tellg());
  f->clear();
  f->seekg(n);
  bool moved = f->good();
  if (moved) {
    std::string result(
        static_cast<std::size_t>(std::min<int64_t>(count, INT64_C(16777211))),
        '\0');
    f->clear();
    f->read(result.data(), result.size());
    result.resize(static_cast<std::size_t>(f->gcount()));
    f->clear();
    f->seekg(here);
    bool _x = f->good();
    return result;
  }
  return "";
}

bool FileDefs::write_bytes_at(const std::shared_ptr<std::fstream> &f, int64_t n,
                              const std::string &s) {
  f->clear();
  int64_t here = std::max<int64_t>(0, f->tellg());
  f->clear();
  f->seekg(n);
  bool moved = f->good();
  if (moved) {
    f->clear();
    f->seekp(0, std::ios::cur);
    f->write(s.data(), s.size());
    f->flush();
    bool result = f->good();
    if (!result) {
      f->clear();
      f->peek();
    }
    f->clear();
    f->seekg(here);
    bool _x = f->good();
    return result;
  }
  return false;
}

Sum<int64_t, bool> FileDefs::move_up(const std::shared_ptr<std::fstream> &f,
                                     int64_t n, int64_t gap, int64_t stop) {
  if (stop <= n) {
    return Sum<int64_t, bool>::inr(true);
  }
  int64_t start;
  if (static_cast<int64_t>(
          (static_cast<uint64_t>(stop) - static_cast<uint64_t>(n)) &
          UINT64_C(9223372036854775807)) <=
      block_size) {
    start = n;
  } else {
    start = static_cast<int64_t>(
        (static_cast<uint64_t>(stop) - static_cast<uint64_t>(block_size)) &
        UINT64_C(9223372036854775807));
  }
  bool written = write_bytes_at(
      f, static_cast<int64_t>(
             (static_cast<uint64_t>(start) + static_cast<uint64_t>(gap)) &
             UINT64_C(9223372036854775807)),
      read_bytes_at(f, start,
                    static_cast<int64_t>((static_cast<uint64_t>(stop) -
                                          static_cast<uint64_t>(start)) &
                                         UINT64_C(9223372036854775807))));
  return written ? Sum<int64_t, bool>::inl(start)
                 : Sum<int64_t, bool>::inr(false);
}

bool FileDefs::insert_into_file(const std::string &path, int64_t n,
                                const std::string &s) {
  auto file =
      std::make_shared<std::fstream>(path, std::ios::binary | std::ios::in |
                                           std::ios::out);
  std::optional<std::shared_ptr<std::fstream>> opened =
      file->is_open() ? std::optional<std::shared_ptr<std::fstream>>(file)
                      : std::optional<std::shared_ptr<std::fstream>>();
  if (opened.has_value()) {
    const std::shared_ptr<std::fstream> &f = *opened;
    f->clear();
    auto here = f->tellg();
    f->seekg(0, std::ios::end);
    int64_t length = std::max<int64_t>(0, f->tellg());
    f->seekg(here);
    int64_t gap = static_cast<int64_t>(std::string_view{s}.size());
    bool moved = itree_iter(
        [=](int64_t stop) { return move_up(f, n, gap, stop); },
        length);
    if (moved) {
      bool written = write_bytes_at(f, n, s);
      f->close();
      return written;
    }
    f->close();
    return false;
  }
  return false;
}
