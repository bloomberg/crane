#include "file_bytes.h"

std::optional<std::shared_ptr<std::fstream>>
FileBytes::reading(const std::string &path) {
  std::error_code ec;
  auto file =
      std::make_shared<std::fstream>(path, std::ios::binary | std::ios::in);
  return file->is_open() &&
         !std::filesystem::is_directory(path, ec)
      ? std::optional<std::shared_ptr<std::fstream>>(file)
      : std::optional<std::shared_ptr<std::fstream>>();
}

std::optional<std::shared_ptr<std::fstream>>
FileBytes::editing(const std::string &path) {
  auto file =
      std::make_shared<std::fstream>(path, std::ios::binary | std::ios::in |
                                           std::ios::out);
  return file->is_open() ? std::optional<std::shared_ptr<std::fstream>>(file)
                         : std::optional<std::shared_ptr<std::fstream>>();
}

std::optional<std::shared_ptr<std::fstream>>
FileBytes::appending(const std::string &path) {
  auto file = std::make_shared<std::fstream>(
      path, std::ios::binary | std::ios::in | std::ios::out | std::ios::app);
  file->seekg(0);
  return file->is_open() ? std::optional<std::shared_ptr<std::fstream>>(file)
                         : std::optional<std::shared_ptr<std::fstream>>();
}

std::optional<std::shared_ptr<std::fstream>>
FileBytes::creating(const std::string &path) {
  auto file = std::make_shared<std::fstream>(
      path, std::ios::binary | std::ios::in | std::ios::out | std::ios::trunc);
  return file->is_open() ? std::optional<std::shared_ptr<std::fstream>>(file)
                         : std::optional<std::shared_ptr<std::fstream>>();
}

std::optional<std::shared_ptr<std::fstream>>
FileBytes::creating_new(const std::string &path) {
  auto file = std::make_shared<std::fstream>(
      path, std::ios::binary | std::ios::in | std::ios::out | std::ios::trunc |
            std::ios::noreplace);
  return file->is_open() ? std::optional<std::shared_ptr<std::fstream>>(file)
                         : std::optional<std::shared_ptr<std::fstream>>();
}

void FileBytes::closing(const std::shared_ptr<std::fstream> &f) { f->close(); }

int64_t FileBytes::tell(const std::shared_ptr<std::fstream> &f) {
  f->clear();
  return std::max<int64_t>(0, f->tellg());
}

int64_t FileBytes::length_of(const std::shared_ptr<std::fstream> &f) {
  f->clear();
  auto here = f->tellg();
  f->seekg(0, std::ios::end);
  int64_t length = std::max<int64_t>(0, f->tellg());
  f->seekg(here);
  return length;
}

bool FileBytes::go_to(const std::shared_ptr<std::fstream> &f, int64_t n) {
  f->clear();
  f->seekg(n);
  return f->good();
}

bool FileBytes::go_from_end(const std::shared_ptr<std::fstream> &f, int64_t n) {
  f->clear();
  f->seekg(-n, std::ios::end);
  return f->good();
}

bool FileBytes::go_on(const std::shared_ptr<std::fstream> &f, int64_t n) {
  f->clear();
  f->seekg(n, std::ios::cur);
  return f->good();
}

bool FileBytes::go_back(const std::shared_ptr<std::fstream> &f, int64_t n) {
  f->clear();
  f->seekg(-n, std::ios::cur);
  return f->good();
}

std::optional<int64_t> FileBytes::next(const std::shared_ptr<std::fstream> &f) {
  f->clear();
  int byte = f->get();
  return byte != EOF ? std::optional<int64_t>(byte) : std::optional<int64_t>();
}

std::optional<int64_t> FileBytes::peek(const std::shared_ptr<std::fstream> &f) {
  f->clear();
  int byte = f->peek();
  return byte != EOF ? std::optional<int64_t>(byte) : std::optional<int64_t>();
}

std::string FileBytes::take(const std::shared_ptr<std::fstream> &f, int64_t n) {
  std::string
  bytes(static_cast<std::size_t>(std::min<int64_t>(n, INT64_C(16777211))),
        '\0');
  f->clear();
  f->read(bytes.data(), bytes.size());
  bytes.resize(static_cast<std::size_t>(f->gcount()));
  return bytes;
}

std::optional<std::string>
FileBytes::line(const std::shared_ptr<std::fstream> &f) {
  std::string line;
  f->clear();
  return std::getline(*f, line) ? std::optional<std::string>(std::move(line))
                                : std::optional<std::string>();
}

bool FileBytes::put(const std::shared_ptr<std::fstream> &f, int64_t b) {
  f->clear();
  f->seekp(0, std::ios::cur);
  f->put(static_cast<char>(b));
  f->flush();
  bool written = f->good();
  if (!written) {
    f->clear();
    f->peek();
  }
  return written;
}

bool FileBytes::write(const std::shared_ptr<std::fstream> &f,
                      const std::string &s) {
  f->clear();
  f->seekp(0, std::ios::cur);
  f->write(s.data(), s.size());
  f->flush();
  bool written = f->good();
  if (!written) {
    f->clear();
    f->peek();
  }
  return written;
}

std::optional<int64_t>
FileBytes::next_at(const std::shared_ptr<std::fstream> &f, int64_t n) {
  return FileDefs::read_byte_at(f, n);
}

std::string FileBytes::take_at(const std::shared_ptr<std::fstream> &f,
                               int64_t n, int64_t count) {
  return FileDefs::read_bytes_at(f, n, count);
}

bool FileBytes::put_at(const std::shared_ptr<std::fstream> &f, int64_t n,
                       int64_t b) {
  return FileDefs::write_byte_at(f, n, b);
}

bool FileBytes::write_at(const std::shared_ptr<std::fstream> &f, int64_t n,
                         const std::string &s) {
  return FileDefs::write_bytes_at(f, n, s);
}

std::optional<int64_t> FileBytes::size(const std::string &path) {
  std::error_code ec;
  auto size = std::filesystem::file_size(path, ec);
  return !ec ? std::optional<int64_t>(static_cast<int64_t>(size))
             : std::optional<int64_t>();
}

bool FileBytes::resize(const std::string &path, int64_t n) {
  std::error_code ec;
  std::filesystem::resize_file(path, n, ec);
  return !ec;
}

bool FileBytes::copy(const std::string &source, const std::string &target) {
  std::error_code ec;
  std::filesystem::copy_file(
      source, target, std::filesystem::copy_options::overwrite_existing, ec);
  return !ec;
}

bool FileBytes::rename(const std::string &source, const std::string &target) {
  std::error_code ec;
  std::filesystem::rename(source, target, ec);
  return !ec;
}

void FileBytes::replace_first(const std::shared_ptr<std::fstream> &f,
                              int64_t b) {
  f->clear();
  f->seekg(INT64_C(0));
  bool _x = f->good();
  f->clear();
  f->seekp(0, std::ios::cur);
  f->put(static_cast<char>(b));
  f->flush();
  bool _x0 = f->good();
  if (!_x0) {
    f->clear();
    f->peek();
  }
  f->clear();
  f->seekg(INT64_C(0));
  f->good();
  f->clear();
  f->seekg(INT64_C(1), std::ios::cur);
  f->good();
}

bool FileBytes::upgrade(const std::string &path) {
  auto file =
      std::make_shared<std::fstream>(path, std::ios::binary | std::ios::in |
                                           std::ios::out);
  std::optional<std::shared_ptr<std::fstream>> opened =
      file->is_open() ? std::optional<std::shared_ptr<std::fstream>>(file)
                      : std::optional<std::shared_ptr<std::fstream>>();
  if (opened.has_value()) {
    const std::shared_ptr<std::fstream> &f = *opened;
    std::optional<int64_t> version = FileDefs::read_byte_at(f, INT64_C(4));
    if (version.has_value()) {
      const int64_t &v = *version;
      if (v < INT64_C(2)) {
        return FileDefs::write_byte_at(f, INT64_C(4), INT64_C(2));
      }
      return false;
    }
    return false;
  }
  return false;
}

uint64_t FileBytes::mask_from(uint64_t fuel,
                              const std::shared_ptr<std::fstream> &f,
                              int64_t key, uint64_t done) {
  while (fuel != 0) {
    f->clear();
    int byte0 = f->get();
    std::optional<int64_t> byte =
        byte0 != EOF ? std::optional<int64_t>(byte0) : std::optional<int64_t>();
    if (byte.has_value()) {
      const int64_t &b = *byte;
      f->clear();
      f->seekg(INT64_C(-1), std::ios::cur);
      bool _x = f->good();
      int64_t lxor1 = b ^ key;
      f->clear();
      f->seekp(0, std::ios::cur);
      f->put(static_cast<char>(lxor1));
      f->flush();
      bool _x0 = f->good();
      if (!_x0) {
        f->clear();
        f->peek();
      }
      ++done;
      --fuel;
    } else {
      return done;
    }
  }
  return done;
}

void FileBytes::reverse_between(uint64_t fuel,
                                const std::shared_ptr<std::fstream> &f,
                                int64_t low, int64_t high) {
  while (fuel != 0) {
    if (high <= static_cast<int64_t>((static_cast<uint64_t>(low) + 1) &
                                     UINT64_C(9223372036854775807))) {
      return;
    }
    int64_t last = static_cast<int64_t>((static_cast<uint64_t>(high) - 1) &
                                        UINT64_C(9223372036854775807));
    std::optional<int64_t> first_byte = FileDefs::read_byte_at(f, low);
    std::optional<int64_t> last_byte = FileDefs::read_byte_at(f, last);
    if (first_byte.has_value()) {
      const int64_t &a = *first_byte;
      if (last_byte.has_value()) {
        const int64_t &b = *last_byte;
        FileDefs::write_byte_at(f, low, b);
        FileDefs::write_byte_at(f, last, a);
        high = last;
        low = static_cast<int64_t>((static_cast<uint64_t>(low) + 1) &
                                   UINT64_C(9223372036854775807));
        --fuel;
      } else {
        return;
      }
    } else {
      return;
    }
  }
}

bool FileBytes::reverse_file(const std::string &path, uint64_t fuel) {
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
    int64_t n = std::max<int64_t>(0, f->tellg());
    f->seekg(here);
    reverse_between(fuel, f, INT64_C(0), n);
    return true;
  }
  return false;
}

List<std::string>
FileBytes::lines_from(uint64_t fuel, const std::shared_ptr<std::fstream> &f) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t fuel;
  };

  struct _after_lines_from {
    std::string l;
  };

  using _frame = std::variant<_call, _after_lines_from>;
  List<std::string> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = List<std::string>::nil();
      } else {
        uint64_t fuel_ = fuel - 1;
        std::string line;
        f->clear();
        std::optional<std::string> next_line =
            std::getline(*f, line) ? std::optional<std::string>(std::move(line))
                                   : std::optional<std::string>();
        if (next_line.has_value()) {
          const std::string &l = *next_line;
          _stack.emplace_back(_after_lines_from{l});
          _stack.emplace_back(_call{fuel_});
        } else {
          _result = List<std::string>::nil();
        }
      }
    } else {
      auto [l] = std::move(std::get<_after_lines_from>(_popped));
      _stack.pop_back();
      List<std::string> rest = std::move(_result);
      _result = List<std::string>::cons(std::move(l), std::move(rest));
    }
  }
  return _result;
}

std::optional<int64_t>
FileBytes::read_u16_at(const std::shared_ptr<std::fstream> &f, int64_t n) {
  std::optional<int64_t> low = FileDefs::read_byte_at(f, n);
  std::optional<int64_t> high = FileDefs::read_byte_at(
      f, static_cast<int64_t>((static_cast<uint64_t>(n) + 1) &
                              UINT64_C(9223372036854775807)));
  if (low.has_value()) {
    const int64_t &l = *low;
    if (high.has_value()) {
      const int64_t &h = *high;
      return std::make_optional<int64_t>(
          static_cast<int64_t>(
              (static_cast<uint64_t>(l) +
               static_cast<uint64_t>(
                   static_cast<int64_t>((256 * static_cast<uint64_t>(h)) &
                                        UINT64_C(9223372036854775807)))) &
              UINT64_C(9223372036854775807)));
    }
    return std::optional<int64_t>();
  }
  return std::optional<int64_t>();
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
