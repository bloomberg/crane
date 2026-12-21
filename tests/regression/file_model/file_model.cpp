#include "file_model.h"

FileModelTest::answer FileModelTest::number(int64_t n) {
  return answer::number(std::make_optional<int64_t>(n));
}

FileModelTest::answer FileModelTest::some_bytes(const std::string &s) {
  return answer::bytes(std::make_optional<std::string>(s));
}

std::string FileModelTest::name(const std::string &dir, uint64_t p) {
  return (dir + [&]() -> std::string {
    if (p == 0) {
      return "/a";
    }
    uint64_t n = p - 1;
    if (n == 0) {
      return "/b";
    }
    return "/c";
  }())
      .substr(0, 16777211);
}

uint64_t
FileModelTest::agreeing_on_handle(const std::shared_ptr<std::fstream> &f,
                                  const List<FileModelTest::handle_op> &ops,
                                  const List<FileModelTest::answer> &expected,
                                  uint64_t done) {
  const List<FileModelTest::answer> *cur_expected = &expected;
  const List<FileModelTest::handle_op> *cur_ops = &ops;
  while (const auto *c =
             std::get_if<List<FileModelTest::handle_op>::Cons>(&cur_ops->v())) {
    const auto &[op, ops0] = *c;
    if (std::holds_alternative<List<FileModelTest::answer>::Nil>(
            cur_expected->v())) {
      return done;
    }
    const auto &[e, expected0] =
        std::get<List<FileModelTest::answer>::Cons>(cur_expected->v());
    FileModelTest::answer a = op.on_handle(f);
    if (a.same(e)) {
      ++done;
      cur_expected = expected0.get();
      cur_ops = ops0.get();
    } else {
      return done;
    }
  }
  return done;
}

uint64_t FileModelTest::agreeing_on_path(
    const std::string &dir, const List<FileModelTest::path_op> &ops,
    const List<FileModelTest::answer> &expected, uint64_t done) {
  const List<FileModelTest::answer> *cur_expected = &expected;
  const List<FileModelTest::path_op> *cur_ops = &ops;
  while (const auto *c =
             std::get_if<List<FileModelTest::path_op>::Cons>(&cur_ops->v())) {
    const auto &[op, ops0] = *c;
    if (std::holds_alternative<List<FileModelTest::answer>::Nil>(
            cur_expected->v())) {
      return done;
    }
    const auto &[e, expected0] =
        std::get<List<FileModelTest::answer>::Cons>(cur_expected->v());
    FileModelTest::answer a = op.on_path(dir);
    if (a.same(e)) {
      ++done;
      cur_expected = expected0.get();
      cur_ops = ops0.get();
    } else {
      return done;
    }
  }
  return done;
}

std::optional<uint64_t> Scripts::replay_editing(const std::string &path) {
  return replay(
      [](std::string _x0) -> std::optional<std::shared_ptr<std::fstream>> {
        auto file = std::make_shared<std::fstream>(
            _x0, std::ios::binary | std::ios::in | std::ios::out);
        return file->is_open() ? std::optional<std::shared_ptr<std::fstream>>(
                                     file)
                               : std::optional<std::shared_ptr<std::fstream>>();
      },
      path,
      editing,
      editing_answers);
}

std::optional<uint64_t> Scripts::replay_reading(const std::string &path) {
  return replay(
      [](std::string _x0) -> std::optional<std::shared_ptr<std::fstream>> {
        std::error_code ec;
        auto file = std::make_shared<std::fstream>(_x0, std::ios::binary |
                                                        std::ios::in);
        return file->is_open() &&
               !std::filesystem::is_directory(_x0, ec)
            ? std::optional<std::shared_ptr<std::fstream>>(file)
            : std::optional<std::shared_ptr<std::fstream>>();
      },
      path,
      reading,
      reading_answers);
}

std::optional<uint64_t> Scripts::replay_appending(const std::string &path) {
  return replay(
      [](std::string _x0) -> std::optional<std::shared_ptr<std::fstream>> {
        auto file = std::make_shared<std::fstream>(
            _x0,
            std::ios::binary | std::ios::in | std::ios::out | std::ios::app);
        file->seekg(0);
        return file->is_open() ? std::optional<std::shared_ptr<std::fstream>>(
                                     file)
                               : std::optional<std::shared_ptr<std::fstream>>();
      },
      path,
      appending,
      appending_answers);
}

std::optional<uint64_t> Scripts::replay_paths(const std::string &dir) {
  uint64_t n = FileModelTest::agreeing_on_path(dir, paths, paths_answers, 0);
  return n == paths.length() ? std::optional<uint64_t>()
                             : std::make_optional<uint64_t>(n);
}

bool Scripts::insert_in(const std::string &path, int64_t n,
                        const std::string &s) {
  return FileDefs::insert_into_file(path, n, s);
}

bool Scripts::delete_in(const std::string &path, int64_t n, int64_t count) {
  return FileDefs::delete_from_file(path, n, count);
}

bool Bool::eqb(bool b1, bool b2) {
  if (b1) {
    return b2;
  }
  return !b2;
}

std::optional<int64_t>
FileDefs::read_byte_at(const std::shared_ptr<std::fstream> &f, int64_t n) {
  f->clear();
  int64_t here = std::max<int64_t>(0, f->tellg());
  f->clear();
  f->seekg(n);
  bool moved = f->good();
  if (moved) {
    f->clear();
    int byte = f->get();
    std::optional<int64_t> result =
        byte != EOF ? std::optional<int64_t>(byte) : std::optional<int64_t>();
    f->clear();
    f->seekg(here);
    bool _x = f->good();
    return result;
  }
  return std::optional<int64_t>();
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

bool FileDefs::write_byte_at(const std::shared_ptr<std::fstream> &f, int64_t n,
                             int64_t b) {
  f->clear();
  int64_t here = std::max<int64_t>(0, f->tellg());
  f->clear();
  f->seekg(n);
  bool moved = f->good();
  if (moved) {
    f->clear();
    f->seekp(0, std::ios::cur);
    f->put(static_cast<char>(b));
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
  int64_t start0;
  if (static_cast<int64_t>(
          (static_cast<uint64_t>(stop) - static_cast<uint64_t>(n)) &
          UINT64_C(9223372036854775807)) <=
      block_size) {
    start0 = n;
  } else {
    start0 = static_cast<int64_t>(
        (static_cast<uint64_t>(stop) - static_cast<uint64_t>(block_size)) &
        UINT64_C(9223372036854775807));
  }
  bool written = write_bytes_at(
      f, static_cast<int64_t>(
             (static_cast<uint64_t>(start0) + static_cast<uint64_t>(gap)) &
             UINT64_C(9223372036854775807)),
      read_bytes_at(f, start0,
                    static_cast<int64_t>((static_cast<uint64_t>(stop) -
                                          static_cast<uint64_t>(start0)) &
                                         UINT64_C(9223372036854775807))));
  return written ? Sum<int64_t, bool>::inl(start0)
                 : Sum<int64_t, bool>::inr(false);
}

Sum<int64_t, bool> FileDefs::move_down(const std::shared_ptr<std::fstream> &f,
                                       int64_t gap, int64_t length0,
                                       int64_t start0) {
  if (length0 <= start0) {
    return Sum<int64_t, bool>::inr(true);
  }
  int64_t count;
  if (static_cast<int64_t>(
          (static_cast<uint64_t>(length0) - static_cast<uint64_t>(start0)) &
          UINT64_C(9223372036854775807)) <=
      block_size) {
    count = static_cast<int64_t>(
        (static_cast<uint64_t>(length0) - static_cast<uint64_t>(start0)) &
        UINT64_C(9223372036854775807));
  } else {
    count = block_size;
  }
  bool written =
      write_bytes_at(f, static_cast<int64_t>((static_cast<uint64_t>(start0) -
                                              static_cast<uint64_t>(gap)) &
                                             UINT64_C(9223372036854775807)),
                     read_bytes_at(f, start0, count));
  return written ? Sum<int64_t, bool>::inl(
                       static_cast<int64_t>((static_cast<uint64_t>(start0) +
                                             static_cast<uint64_t>(count)) &
                                            UINT64_C(9223372036854775807)))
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
    int64_t length0 = std::max<int64_t>(0, f->tellg());
    f->seekg(here);
    int64_t gap = static_cast<int64_t>(std::string_view{s}.size());
    bool moved = itree_iter(
        [=](int64_t stop) { return move_up(f, n, gap, stop); },
        length0);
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

bool FileDefs::delete_from_file(const std::string &path, int64_t n,
                                int64_t count) {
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
    int64_t length0 = std::max<int64_t>(0, f->tellg());
    f->seekg(here);
    if (length0 <= n) {
      f->close();
      return true;
    }
    int64_t gap;
    if (static_cast<int64_t>(
            (static_cast<uint64_t>(length0) - static_cast<uint64_t>(n)) &
            UINT64_C(9223372036854775807)) <=
        count) {
      gap = static_cast<int64_t>(
          (static_cast<uint64_t>(length0) - static_cast<uint64_t>(n)) &
          UINT64_C(9223372036854775807));
    } else {
      gap = count;
    }
    auto f1 =
        [=](int64_t start0) { return move_down(f, gap, length0, start0); };
    int64_t add1 = static_cast<int64_t>(
        (static_cast<uint64_t>(n) + static_cast<uint64_t>(gap)) &
        UINT64_C(9223372036854775807));
    bool moved = itree_iter(std::move(f1), add1);
    f->close();
    if (moved) {
      std::error_code ec;
      std::filesystem::resize_file(
          path,
          static_cast<int64_t>(
              (static_cast<uint64_t>(length0) - static_cast<uint64_t>(gap)) &
              UINT64_C(9223372036854775807)),
          ec);
      return !ec;
    }
    return false;
  }
  return false;
}
