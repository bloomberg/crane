#pragma once
/// @file
/// The model of files (`Model.File`) against the C++ that performs the same
/// operations: scripts of pseudo-random operations, whose answers the model
/// computes here, are run again on real files by the extracted program, which
/// compares what each answers. And a program proved correct in the model.

#include <algorithm>
#include <atomic>
#include <crane_itree.h>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <initializer_list>
#include <ios>
#include <iostream>
#include <iterator>
#include <memory>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <system_error>
#include <type_traits>
#include <utility>
#include <variant>

struct Bool {
  static bool eqb(bool b1, bool b2);
};

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`.
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    A a0;
  };

  struct Inr {
    B a0;
  };

  using variant_t = std::variant<Inl, Inr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum() {}

  explicit Sum(Inl _v) : v_(std::move(_v)) {}

  explicit Sum(Inr _v) : v_(std::move(_v)) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

enum class Comparison { EQ, LT, GT };

struct File {
  /// The byte numbered @p n, or `None` past the end.
  static std::optional<int64_t>
  read_byte_at(const std::shared_ptr<std::fstream> &f, int64_t n);
  /// The @p count bytes from the one numbered @p n: fewer where the file ends
  /// first (`read_bytes`).
  static std::string read_bytes_at(const std::shared_ptr<std::fstream> &f,
                                   int64_t n, int64_t count);
  /// Overwrite the byte numbered @p n by @p b modulo 256.
  static bool write_byte_at(const std::shared_ptr<std::fstream> &f, int64_t n,
                            int64_t b);
  /// Overwrite the bytes from the one numbered @p n by those of @p s.
  static bool write_bytes_at(const std::shared_ptr<std::fstream> &f, int64_t n,
                             const std::string &s);
  /// How many bytes are moved at a time.
  static constexpr int64_t block_size = INT64_C(65536);
  /// One step of moving the bytes numbered @p n to `stop - 1` of @p f on by
  /// @p gap, from the last block to the first, so that none is overwritten
  /// before it is read. Answers with the @p stop of the next step, or whether
  /// all were moved.
  static Sum<int64_t, bool> move_up(const std::shared_ptr<std::fstream> &f,
                                    int64_t n, int64_t gap, int64_t stop);
  /// One step of moving the bytes numbered `start` to `length - 1` of @p f back
  /// by @p gap, from the first block to the last.
  static Sum<int64_t, bool> move_down(const std::shared_ptr<std::fstream> &f,
                                      int64_t gap, int64_t length0,
                                      int64_t start0);
  /// Insert the bytes of @p s into the file at @p path, before the byte
  /// numbered @p n, which comes after them with all that follow it. Past the
  /// end, the bytes between are zero. `false` if there is no such file, or it
  /// could not all be written.
  static bool insert_into_file(const std::string &path, int64_t n,
                               const std::string &s);
  /// Delete @p count bytes of the file at @p path, from the one numbered @p n,
  /// or as many as there are. `false` if there is no such file, or it could not
  /// be changed.
  static bool delete_from_file(const std::string &path, int64_t n,
                               int64_t count);
};

struct FileModelTest {
  /// What an operation answers.
  struct answer {
    // TYPES
    struct Did {
      bool b;
    };

    struct Number {
      std::optional<int64_t> n;
    };

    struct Bytes {
      std::optional<std::string> s;
    };

    using variant_t = std::variant<Did, Number, Bytes>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    answer() {}

    explicit answer(Did _v) : v_(std::move(_v)) {}

    explicit answer(Number _v) : v_(std::move(_v)) {}

    explicit answer(Bytes _v) : v_(std::move(_v)) {}

    static answer did(bool b) { return answer(Did{b}); }

    static answer number(std::optional<int64_t> n) { return answer(Number{n}); }

    static answer bytes(std::optional<std::string> s) {
      return answer(Bytes{std::move(s)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    bool same(const answer &b) const {
      if (std::holds_alternative<Did>(this->v())) {
        const auto &[x] = std::get<Did>(this->v());
        if (std::holds_alternative<Did>(b.v())) {
          const auto &[y] = std::get<Did>(b.v());
          return Bool::eqb(x, y);
        } else {
          return false;
        }
      } else if (std::holds_alternative<Number>(this->v())) {
        const auto &[n] = std::get<Number>(this->v());
        if (n.has_value()) {
          const int64_t &x = *n;
          if (std::holds_alternative<Number>(b.v())) {
            const auto &[n0] = std::get<Number>(b.v());
            if (n0.has_value()) {
              const int64_t &y = *n0;
              return x == y;
            }
            return false;
          } else {
            return false;
          }
        } else {
          if (std::holds_alternative<Number>(b.v())) {
            const auto &[n0] = std::get<Number>(b.v());
            return !n0.has_value();
          } else {
            return false;
          }
        }
      } else {
        const auto &[s] = std::get<Bytes>(this->v());
        if (s.has_value()) {
          const std::string &x = *s;
          if (std::holds_alternative<Bytes>(b.v())) {
            const auto &[s0] = std::get<Bytes>(b.v());
            if (s0.has_value()) {
              const std::string &y = *s0;
              switch (static_cast<Comparison>(
                          ((std::string_view{x}) < (std::string_view{y})) +
                          2 *
                          ((std::string_view{x}) > (std::string_view{y})))) {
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
        } else {
          if (std::holds_alternative<Bytes>(b.v())) {
            const auto &[s0] = std::get<Bytes>(b.v());
            return !s0.has_value();
          } else {
            return false;
          }
        }
      }
    }
  };

  struct handle_op {
    // TYPES
    struct Tell {};

    struct Length {};

    struct To {
      int64_t n;
    };

    struct FromEnd {
      int64_t n;
    };

    struct Forward {
      int64_t n;
    };

    struct Back {
      int64_t n;
    };

    struct Next {};

    struct Peek {};

    struct Take {
      int64_t n;
    };

    struct Line {};

    struct Put {
      int64_t b;
    };

    struct Write {
      std::string s;
    };

    struct NextAt {
      int64_t n;
    };

    struct TakeAt {
      int64_t n;
      int64_t count;
    };

    struct PutAt {
      int64_t n;
      int64_t b;
    };

    struct WriteAt {
      int64_t n;
      std::string s;
    };

    using variant_t =
        std::variant<Tell, Length, To, FromEnd, Forward, Back, Next, Peek, Take,
                     Line, Put, Write, NextAt, TakeAt, PutAt, WriteAt>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    handle_op() {}

    explicit handle_op(Tell _v) : v_(_v) {}

    explicit handle_op(Length _v) : v_(_v) {}

    explicit handle_op(To _v) : v_(std::move(_v)) {}

    explicit handle_op(FromEnd _v) : v_(std::move(_v)) {}

    explicit handle_op(Forward _v) : v_(std::move(_v)) {}

    explicit handle_op(Back _v) : v_(std::move(_v)) {}

    explicit handle_op(Next _v) : v_(_v) {}

    explicit handle_op(Peek _v) : v_(_v) {}

    explicit handle_op(Take _v) : v_(std::move(_v)) {}

    explicit handle_op(Line _v) : v_(_v) {}

    explicit handle_op(Put _v) : v_(std::move(_v)) {}

    explicit handle_op(Write _v) : v_(std::move(_v)) {}

    explicit handle_op(NextAt _v) : v_(std::move(_v)) {}

    explicit handle_op(TakeAt _v) : v_(std::move(_v)) {}

    explicit handle_op(PutAt _v) : v_(std::move(_v)) {}

    explicit handle_op(WriteAt _v) : v_(std::move(_v)) {}

    static handle_op tell() { return handle_op(Tell{}); }

    static handle_op length() { return handle_op(Length{}); }

    static handle_op to(int64_t n) { return handle_op(To{n}); }

    static handle_op fromend(int64_t n) { return handle_op(FromEnd{n}); }

    static handle_op forward(int64_t n) { return handle_op(Forward{n}); }

    static handle_op back(int64_t n) { return handle_op(Back{n}); }

    static handle_op next() { return handle_op(Next{}); }

    static handle_op peek() { return handle_op(Peek{}); }

    static handle_op take(int64_t n) { return handle_op(Take{n}); }

    static handle_op line() { return handle_op(Line{}); }

    static handle_op put(int64_t b) { return handle_op(Put{b}); }

    static handle_op write(std::string s) {
      return handle_op(Write{std::move(s)});
    }

    static handle_op nextat(int64_t n) { return handle_op(NextAt{n}); }

    static handle_op takeat(int64_t n, int64_t count) {
      return handle_op(TakeAt{n, count});
    }

    static handle_op putat(int64_t n, int64_t b) {
      return handle_op(PutAt{n, b});
    }

    static handle_op writeat(int64_t n, std::string s) {
      return handle_op(WriteAt{n, std::move(s)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    answer on_handle(const std::shared_ptr<std::fstream> &f) const {
      if (std::holds_alternative<Tell>(this->v())) {
        f->clear();
        int64_t n = std::max<int64_t>(0, f->tellg());
        return number(n);
      } else if (std::holds_alternative<Length>(this->v())) {
        f->clear();
        auto here = f->tellg();
        f->seekg(0, std::ios::end);
        int64_t n = std::max<int64_t>(0, f->tellg());
        f->seekg(here);
        return number(n);
      } else if (std::holds_alternative<To>(this->v())) {
        const auto &[n] = std::get<To>(this->v());
        f->clear();
        f->seekg(n);
        bool b = f->good();
        return answer::did(b);
      } else if (std::holds_alternative<FromEnd>(this->v())) {
        const auto &[n] = std::get<FromEnd>(this->v());
        f->clear();
        f->seekg(-n, std::ios::end);
        bool b = f->good();
        return answer::did(b);
      } else if (std::holds_alternative<Forward>(this->v())) {
        const auto &[n] = std::get<Forward>(this->v());
        f->clear();
        f->seekg(n, std::ios::cur);
        bool b = f->good();
        return answer::did(b);
      } else if (std::holds_alternative<Back>(this->v())) {
        const auto &[n] = std::get<Back>(this->v());
        f->clear();
        f->seekg(-n, std::ios::cur);
        bool b = f->good();
        return answer::did(b);
      } else if (std::holds_alternative<Next>(this->v())) {
        f->clear();
        int byte = f->get();
        std::optional<int64_t> b = byte != EOF ? std::optional<int64_t>(byte)
                                               : std::optional<int64_t>();
        return answer::number(b);
      } else if (std::holds_alternative<Peek>(this->v())) {
        f->clear();
        int byte0 = f->peek();
        std::optional<int64_t> b = byte0 != EOF ? std::optional<int64_t>(byte0)
                                                : std::optional<int64_t>();
        return answer::number(b);
      } else if (std::holds_alternative<Take>(this->v())) {
        const auto &[n] = std::get<Take>(this->v());
        std::string
        s(static_cast<std::size_t>(std::min<int64_t>(n, INT64_C(16777211))),
          '\0');
        f->clear();
        f->read(s.data(), s.size());
        s.resize(static_cast<std::size_t>(f->gcount()));
        return some_bytes(s);
      } else if (std::holds_alternative<Line>(this->v())) {
        std::string line;
        f->clear();
        std::optional<std::string> s =
            std::getline(*f, line) ? std::optional<std::string>(std::move(line))
                                   : std::optional<std::string>();
        return answer::bytes(std::move(s));
      } else if (std::holds_alternative<Put>(this->v())) {
        const auto &[b] = std::get<Put>(this->v());
        f->clear();
        f->seekp(0, std::ios::cur);
        f->put(static_cast<char>(b));
        f->flush();
        bool b0 = f->good();
        if (!b0) {
          f->clear();
          f->peek();
        }
        return answer::did(b0);
      } else if (std::holds_alternative<Write>(this->v())) {
        const auto &[s] = std::get<Write>(this->v());
        f->clear();
        f->seekp(0, std::ios::cur);
        f->write(s.data(), s.size());
        f->flush();
        bool b = f->good();
        if (!b) {
          f->clear();
          f->peek();
        }
        return answer::did(b);
      } else if (std::holds_alternative<NextAt>(this->v())) {
        const auto &[n] = std::get<NextAt>(this->v());
        std::optional<int64_t> b = File::read_byte_at(f, n);
        return answer::number(b);
      } else if (std::holds_alternative<TakeAt>(this->v())) {
        const auto &[n, count] = std::get<TakeAt>(this->v());
        return some_bytes(File::read_bytes_at(f, n, count));
      } else if (std::holds_alternative<PutAt>(this->v())) {
        const auto &[n, b] = std::get<PutAt>(this->v());
        bool b0 = File::write_byte_at(f, n, b);
        return answer::did(b0);
      } else {
        const auto &[n, s] = std::get<WriteAt>(this->v());
        bool b = File::write_bytes_at(f, n, s);
        return answer::did(b);
      }
    }
  };

  static answer number(int64_t n);
  static answer some_bytes(const std::string &s);

  struct path_op {
    // TYPES
    struct Size {
      uint64_t p;
    };

    struct Resize {
      uint64_t p;
      int64_t n;
    };

    struct Copy {
      uint64_t p;
      uint64_t q;
    };

    struct Rename {
      uint64_t p;
      uint64_t q;
    };

    struct Insert {
      uint64_t p;
      int64_t n;
      std::string s;
    };

    struct Delete {
      uint64_t p;
      int64_t n;
      int64_t count;
    };

    struct Read {
      uint64_t p;
    };

    struct Overwrite {
      uint64_t p;
      std::string s;
    };

    struct Append {
      uint64_t p;
      std::string s;
    };

    struct Exists {
      uint64_t p;
    };

    struct Remove {
      uint64_t p;
    };

    using variant_t = std::variant<Size, Resize, Copy, Rename, Insert, Delete,
                                   Read, Overwrite, Append, Exists, Remove>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    path_op() {}

    explicit path_op(Size _v) : v_(std::move(_v)) {}

    explicit path_op(Resize _v) : v_(std::move(_v)) {}

    explicit path_op(Copy _v) : v_(std::move(_v)) {}

    explicit path_op(Rename _v) : v_(std::move(_v)) {}

    explicit path_op(Insert _v) : v_(std::move(_v)) {}

    explicit path_op(Delete _v) : v_(std::move(_v)) {}

    explicit path_op(Read _v) : v_(std::move(_v)) {}

    explicit path_op(Overwrite _v) : v_(std::move(_v)) {}

    explicit path_op(Append _v) : v_(std::move(_v)) {}

    explicit path_op(Exists _v) : v_(std::move(_v)) {}

    explicit path_op(Remove _v) : v_(std::move(_v)) {}

    static path_op size(uint64_t p) { return path_op(Size{p}); }

    static path_op resize(uint64_t p, int64_t n) {
      return path_op(Resize{p, n});
    }

    static path_op copy(uint64_t p, uint64_t q) { return path_op(Copy{p, q}); }

    static path_op rename(uint64_t p, uint64_t q) {
      return path_op(Rename{p, q});
    }

    static path_op insert(uint64_t p, int64_t n, std::string s) {
      return path_op(Insert{p, n, std::move(s)});
    }

    static path_op Delete_(uint64_t p, int64_t n, int64_t count) {
      return path_op(Delete{p, n, count});
    }

    static path_op read(uint64_t p) { return path_op(Read{p}); }

    static path_op overwrite(uint64_t p, std::string s) {
      return path_op(Overwrite{p, std::move(s)});
    }

    static path_op append(uint64_t p, std::string s) {
      return path_op(Append{p, std::move(s)});
    }

    static path_op exists(uint64_t p) { return path_op(Exists{p}); }

    static path_op remove(uint64_t p) { return path_op(Remove{p}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    answer on_path(const std::string &dir) const {
      if (std::holds_alternative<Size>(this->v())) {
        const auto &[p] = std::get<Size>(this->v());
        std::error_code ec;
        auto size = std::filesystem::file_size(name(dir, p), ec);
        std::optional<int64_t> n =
            !ec ? std::optional<int64_t>(static_cast<int64_t>(size))
                : std::optional<int64_t>();
        return answer::number(n);
      } else if (std::holds_alternative<Resize>(this->v())) {
        const auto &[p, n] = std::get<Resize>(this->v());
        std::error_code ec0;
        std::filesystem::resize_file(name(dir, p), n, ec0);
        bool b = !ec0;
        return answer::did(b);
      } else if (std::holds_alternative<Copy>(this->v())) {
        const auto &[p, q] = std::get<Copy>(this->v());
        auto name1 = name(dir, p);
        std::error_code ec1;
        std::filesystem::copy_file(
            std::move(name1), name(dir, q),
            std::filesystem::copy_options::overwrite_existing, ec1);
        bool b = !ec1;
        return answer::did(b);
      } else if (std::holds_alternative<Rename>(this->v())) {
        const auto &[p, q] = std::get<Rename>(this->v());
        auto name3 = name(dir, p);
        std::error_code ec2;
        std::filesystem::rename(std::move(name3), name(dir, q), ec2);
        bool b = !ec2;
        return answer::did(b);
      } else if (std::holds_alternative<Insert>(this->v())) {
        const auto &[p, n, s] = std::get<Insert>(this->v());
        bool b = File::insert_into_file(name(dir, p), n, s);
        return answer::did(b);
      } else if (std::holds_alternative<Delete>(this->v())) {
        const auto &[p, n, count] = std::get<Delete>(this->v());
        bool b = File::delete_from_file(name(dir, p), n, count);
        return answer::did(b);
      } else if (std::holds_alternative<Read>(this->v())) {
        const auto &[p] = std::get<Read>(this->v());
        std::error_code ec3;
        bool b = std::filesystem::exists(name(dir, p), ec3);
        if (b) {
          auto name5 = name(dir, p);
          std::string s;
          {
            std::ifstream file(name5);
            if (file) {
              s.assign(std::istreambuf_iterator<char>(file),
                       std::istreambuf_iterator<char>());
            } else {
              std::cerr << "Failed to open file " << name5 << '\n';
            }
          }
          return some_bytes(s);
        }
        return answer::bytes(std::optional<std::string>());
      } else if (std::holds_alternative<Overwrite>(this->v())) {
        const auto &[p, s] = std::get<Overwrite>(this->v());
        {
          std::ofstream file0(name(dir, p));
          file0 << s;
        }
        return answer::did(true);
      } else if (std::holds_alternative<Append>(this->v())) {
        const auto &[p, s] = std::get<Append>(this->v());
        {
          std::ofstream file1(name(dir, p), std::ios::app);
          file1 << s;
        }
        return answer::did(true);
      } else if (std::holds_alternative<Exists>(this->v())) {
        const auto &[p] = std::get<Exists>(this->v());
        std::error_code ec4;
        bool b = std::filesystem::exists(name(dir, p), ec4);
        return answer::did(b);
      } else {
        const auto &[p] = std::get<Remove>(this->v());
        std::error_code ec5;
        std::filesystem::remove(name(dir, p), ec5);
        return answer::did(true);
      }
    }
  };

  /// The file numbered @p p in the directory @p dir.
  static std::string name(const std::string &dir, uint64_t p);
  /// How many answers of @p ops come before the first that is not the one
  /// @p expected: all of them, if none differs.
  static uint64_t
  agreeing_on_handle(const std::shared_ptr<std::fstream> &f,
                     const List<handle_op> &ops, const List<answer> &expected,
                     uint64_t done);
  static uint64_t agreeing_on_path(const std::string &dir,
                                   const List<path_op> &ops,
                                   const List<answer> &expected, uint64_t done);
  [[gnu::used]] static inline const std::string start =
      "one\ntwo\n\nthree and the rest";

  /// A file of contents `FileModelTest::start`, opened by @p open, and what
  /// @p use does with it.
  ///
  /// @tparam F callable for parameter @p open
  template <typename A, typename F, typename G>
    requires std::is_invocable_r_v<std::optional<std::shared_ptr<std::fstream>>,
                                   F &, const std::string &>
  static A on_start(F &&open, const std::string &path, const A &otherwise,
                    G &&use) {
    {
      std::ofstream file(path);
      file << start;
    }
    std::optional<std::shared_ptr<std::fstream>> opened = open(path);
    if (opened.has_value()) {
      const std::shared_ptr<std::fstream> &f = *opened;
      return use(f);
    }
    return otherwise;
  }
};

struct Scripts {
  [[gnu::used]] static inline const List<FileModelTest::handle_op> editing =
      List<FileModelTest::handle_op>::of({
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::put(INT64_C(165)),
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::write("\310\377"),
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::putat(INT64_C(27), INT64_C(462)),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::writeat(INT64_C(34), "y\310\377\310"),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::nextat(INT64_C(22)),
          FileModelTest::handle_op::peek(), FileModelTest::handle_op::line(),
          FileModelTest::handle_op::to(INT64_C(7)),
          FileModelTest::handle_op::next(),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::putat(INT64_C(39), INT64_C(376)),
          FileModelTest::handle_op::tell(), FileModelTest::handle_op::line(),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::nextat(INT64_C(14)),
          FileModelTest::handle_op::writeat(INT64_C(20), ""),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::nextat(INT64_C(8)),
          FileModelTest::handle_op::write(""),
          FileModelTest::handle_op::takeat(INT64_C(32), INT64_C(0)),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::put(INT64_C(234)),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::nextat(INT64_C(24)),
          FileModelTest::handle_op::nextat(INT64_C(40)),
          FileModelTest::handle_op::putat(INT64_C(7), INT64_C(81)),
          FileModelTest::handle_op::peek(), FileModelTest::handle_op::length(),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::write(""),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::takeat(INT64_C(37), INT64_C(0)),
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::write("\377"),
          FileModelTest::handle_op::put(INT64_C(670)),
          FileModelTest::handle_op::to(INT64_C(11)),
          FileModelTest::handle_op::nextat(INT64_C(9)),
          FileModelTest::handle_op::peek(),
          FileModelTest::handle_op::writeat(INT64_C(14), ""),
          FileModelTest::handle_op::writeat(INT64_C(26), "\n\ne\n"),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::writeat(INT64_C(22),
                                            std::string("q\000\310", 3)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::peek(),
          FileModelTest::handle_op::to(INT64_C(13)),
          FileModelTest::handle_op::to(INT64_C(7)),
          FileModelTest::handle_op::fromend(INT64_C(39)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::takeat(INT64_C(4), INT64_C(0)),
          FileModelTest::handle_op::fromend(INT64_C(19)),
          FileModelTest::handle_op::to(INT64_C(25)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::takeat(INT64_C(24), INT64_C(0)),
          FileModelTest::handle_op::peek(),
          FileModelTest::handle_op::nextat(INT64_C(42)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::takeat(INT64_C(20), INT64_C(0)),
          FileModelTest::handle_op::next(),
          FileModelTest::handle_op::nextat(INT64_C(26)),
          FileModelTest::handle_op::to(INT64_C(27)),
          FileModelTest::handle_op::takeat(INT64_C(26), INT64_C(0)),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::write(std::string("\000", 1)),
          FileModelTest::handle_op::putat(INT64_C(28), INT64_C(255)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::write("\310\n"),
          FileModelTest::handle_op::putat(INT64_C(36), INT64_C(297)),
          FileModelTest::handle_op::next(),
          FileModelTest::handle_op::write("y\377"),
          FileModelTest::handle_op::fromend(INT64_C(39)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::put(INT64_C(104)),
          FileModelTest::handle_op::next(), FileModelTest::handle_op::length(),
          FileModelTest::handle_op::peek(), FileModelTest::handle_op::next(),
          FileModelTest::handle_op::fromend(INT64_C(39)),
          FileModelTest::handle_op::peek(), FileModelTest::handle_op::peek(),
          FileModelTest::handle_op::next(),
          FileModelTest::handle_op::write("\n"),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::fromend(INT64_C(21)),
          FileModelTest::handle_op::next(),
          FileModelTest::handle_op::to(INT64_C(12)),
          FileModelTest::handle_op::write(""),
          FileModelTest::handle_op::nextat(INT64_C(14)),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::to(INT64_C(33)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::to(INT64_C(7)),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::next(), FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::write("\310\310"),
          FileModelTest::handle_op::write(std::string("\000\n\377", 3)),
          FileModelTest::handle_op::fromend(INT64_C(32)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::fromend(INT64_C(17)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::write(std::string("\000", 1)),
          FileModelTest::handle_op::peek(), FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::put(INT64_C(340)),
          FileModelTest::handle_op::putat(INT64_C(35), INT64_C(392)),
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::write(std::string("p\377\000\000i", 5)),
          FileModelTest::handle_op::write("h"),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::nextat(INT64_C(6)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::putat(INT64_C(13), INT64_C(672)),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::put(INT64_C(679)),
          FileModelTest::handle_op::put(INT64_C(603)),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::putat(INT64_C(31), INT64_C(520)),
          FileModelTest::handle_op::put(INT64_C(143)),
          FileModelTest::handle_op::fromend(INT64_C(5)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::takeat(INT64_C(3), INT64_C(0)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::writeat(INT64_C(42),
                                            std::string("\310\000i\000", 4)),
          FileModelTest::handle_op::put(INT64_C(220)),
          FileModelTest::handle_op::writeat(INT64_C(35), "bvl"),
          FileModelTest::handle_op::fromend(INT64_C(5)),
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::put(INT64_C(500)),
          FileModelTest::handle_op::to(INT64_C(35)),
          FileModelTest::handle_op::putat(INT64_C(3), INT64_C(122)),
          FileModelTest::handle_op::to(INT64_C(19)),
          FileModelTest::handle_op::write(std::string("\000\000", 2)),
          FileModelTest::handle_op::next(), FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::nextat(INT64_C(44)),
          FileModelTest::handle_op::put(INT64_C(7)),
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::to(INT64_C(28)),
          FileModelTest::handle_op::write("")});
  [[gnu::used]] static inline const List<FileModelTest::answer> editing_answers =
      List<FileModelTest::answer>::of({
          FileModelTest::answer::number(std::make_optional<int64_t>(INT64_C(0))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(1))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(3))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(""))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(32))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(10))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(10))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(std::make_optional<int64_t>(INT64_C(8))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(40))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(32))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(std::make_optional<std::string>(
              std::string("three and the "
                          "rest\316\000\000\000\000\000\000y\310\377\310\000x",
                          31))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(10))),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(40))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(101))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(234))),
          FileModelTest::answer::did(true),
          FileModelTest::answer::number(std::optional<int64_t>()),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(41))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(""))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(41))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(116))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(114))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(114))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string("twoQ"))),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(
                                                        "three and "
                                                        "theq\000\310s",
                                                        17))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string("s"))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(10))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(158))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(10))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(10))),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(43))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string("\377"))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(std::make_optional<int64_t>(INT64_C(0))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(119))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(43))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(111))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(111))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(104))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(104))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(104))),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string("oQ"))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(113))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(32))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(43))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(81))),
          FileModelTest::answer::number(std::make_optional<int64_t>(INT64_C(8))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(""))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(0))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(27))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(28))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(std::make_optional<std::string>(
              std::string("\377\210)\310\000x\352\377\236", 9))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(111))),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(45))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(45))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(41))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(101))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(22))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(105))),
          FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(23))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true)});
  [[gnu::used]] static inline const List<FileModelTest::handle_op> reading =
      List<FileModelTest::handle_op>::of({
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::nextat(INT64_C(14)),
          FileModelTest::handle_op::to(INT64_C(2)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::put(INT64_C(647)),
          FileModelTest::handle_op::write(""),
          FileModelTest::handle_op::nextat(INT64_C(6)),
          FileModelTest::handle_op::put(INT64_C(547)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::to(INT64_C(44)),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::putat(INT64_C(19), INT64_C(197)),
          FileModelTest::handle_op::put(INT64_C(406)),
          FileModelTest::handle_op::takeat(INT64_C(44), INT64_C(0)),
          FileModelTest::handle_op::put(INT64_C(364)),
          FileModelTest::handle_op::nextat(INT64_C(39)),
          FileModelTest::handle_op::next(),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::write(""),
          FileModelTest::handle_op::write(""),
          FileModelTest::handle_op::putat(INT64_C(21), INT64_C(135)),
          FileModelTest::handle_op::peek(),
          FileModelTest::handle_op::nextat(INT64_C(40)),
          FileModelTest::handle_op::peek(), FileModelTest::handle_op::line(),
          FileModelTest::handle_op::nextat(INT64_C(16)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::to(INT64_C(8)),
          FileModelTest::handle_op::write(std::string("\nx\000\310", 4)),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::putat(INT64_C(41), INT64_C(553)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::put(INT64_C(264)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::tell(), FileModelTest::handle_op::line(),
          FileModelTest::handle_op::writeat(INT64_C(2), "\n"),
          FileModelTest::handle_op::putat(INT64_C(33), INT64_C(13)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::nextat(INT64_C(25)),
          FileModelTest::handle_op::to(INT64_C(26)),
          FileModelTest::handle_op::next(),
          FileModelTest::handle_op::to(INT64_C(25)),
          FileModelTest::handle_op::nextat(INT64_C(18)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::write("y\377"),
          FileModelTest::handle_op::write(std::string("j\310\377\000", 4)),
          FileModelTest::handle_op::length(), FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::write(std::string("\000\000", 2)),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::takeat(INT64_C(41), INT64_C(0)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::fromend(INT64_C(9)),
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::fromend(INT64_C(43)),
          FileModelTest::handle_op::next(),
          FileModelTest::handle_op::nextat(INT64_C(24)),
          FileModelTest::handle_op::putat(INT64_C(18), INT64_C(116)),
          FileModelTest::handle_op::putat(INT64_C(37), INT64_C(107)),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::write(""),
          FileModelTest::handle_op::to(INT64_C(0)),
          FileModelTest::handle_op::to(INT64_C(15)),
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::to(INT64_C(4)),
          FileModelTest::handle_op::fromend(INT64_C(22)),
          FileModelTest::handle_op::write(""),
          FileModelTest::handle_op::to(INT64_C(2)),
          FileModelTest::handle_op::next(),
          FileModelTest::handle_op::to(INT64_C(23)),
          FileModelTest::handle_op::write(""), FileModelTest::handle_op::next(),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::to(INT64_C(4)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::putat(INT64_C(10), INT64_C(621)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::putat(INT64_C(8), INT64_C(663)),
          FileModelTest::handle_op::nextat(INT64_C(36)),
          FileModelTest::handle_op::writeat(INT64_C(4),
                                            std::string("\000\n\310\n", 4)),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::writeat(INT64_C(34), "u\n\377w"),
          FileModelTest::handle_op::put(INT64_C(234)),
          FileModelTest::handle_op::write("\377\377xa\310"),
          FileModelTest::handle_op::to(INT64_C(2)),
          FileModelTest::handle_op::peek(),
          FileModelTest::handle_op::writeat(INT64_C(43), "bz"),
          FileModelTest::handle_op::write(""),
          FileModelTest::handle_op::put(INT64_C(558)),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::nextat(INT64_C(29)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::fromend(INT64_C(33)),
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::fromend(INT64_C(7)),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::to(INT64_C(14)),
          FileModelTest::handle_op::takeat(INT64_C(6), INT64_C(0)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::nextat(INT64_C(39)),
          FileModelTest::handle_op::tell(), FileModelTest::handle_op::peek(),
          FileModelTest::handle_op::line(), FileModelTest::handle_op::length(),
          FileModelTest::handle_op::writeat(INT64_C(23), "\310uz"),
          FileModelTest::handle_op::put(INT64_C(645)),
          FileModelTest::handle_op::write(""),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::putat(INT64_C(22), INT64_C(531)),
          FileModelTest::handle_op::write("\310\310r"),
          FileModelTest::handle_op::next()});
  [[gnu::used]] static inline const List<FileModelTest::answer> reading_answers =
      List<FileModelTest::answer>::of({
          FileModelTest::answer::number(std::make_optional<int64_t>(INT64_C(0))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(32))),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(""))),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(111))),
          FileModelTest::answer::did(false), FileModelTest::answer::bytes(
                                                 std::make_optional<std::string>(
                                                     std::string("e"))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(27))),
          FileModelTest::answer::did(false), FileModelTest::answer::did(false),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(false),
          FileModelTest::answer::number(std::optional<int64_t>()),
          FileModelTest::answer::number(std::optional<int64_t>()),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false),
          FileModelTest::answer::number(std::optional<int64_t>()),
          FileModelTest::answer::number(std::optional<int64_t>()),
          FileModelTest::answer::number(std::optional<int64_t>()),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(110))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false), FileModelTest::answer::number(
                                                 std::make_optional<int64_t>(
                                                     INT64_C(27))),
          FileModelTest::answer::did(false), FileModelTest::answer::bytes(
                                                 std::make_optional<std::string>(
                                                     std::string(""))),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::number(std::make_optional<int64_t>(INT64_C(8))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(false), FileModelTest::answer::did(false),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(115))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(116))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(32))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::did(false), FileModelTest::answer::number(
                                                 std::make_optional<int64_t>(
                                                     INT64_C(27))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(25))),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(18))),
          FileModelTest::answer::did(false), FileModelTest::answer::number(
                                                 std::make_optional<int64_t>(
                                                     INT64_C(32))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(101))),
          FileModelTest::answer::did(false), FileModelTest::answer::did(false),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(27))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(15))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(101))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(114))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(""))),
          FileModelTest::answer::did(false), FileModelTest::answer::bytes(
                                                 std::make_optional<std::string>(
                                                     std::string("two"))),
          FileModelTest::answer::did(false),
          FileModelTest::answer::number(std::optional<int64_t>()),
          FileModelTest::answer::did(false), FileModelTest::answer::number(
                                                 std::make_optional<int64_t>(
                                                     INT64_C(27))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(8))),
          FileModelTest::answer::did(false), FileModelTest::answer::did(false),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(101))),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(27))),
          FileModelTest::answer::number(std::optional<int64_t>()),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string("e"))),
          FileModelTest::answer::did(false), FileModelTest::answer::number(
                                                 std::make_optional<int64_t>(
                                                     INT64_C(4))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string("he rest"))),
          FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(" and the rest"))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::number(std::optional<int64_t>()),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(27))),
          FileModelTest::answer::number(std::optional<int64_t>()),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(27))),
          FileModelTest::answer::did(false), FileModelTest::answer::did(false),
          FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(27))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::did(false),
          FileModelTest::answer::number(std::optional<int64_t>())});
  [[gnu::used]] static inline const List<FileModelTest::handle_op> appending =
      List<FileModelTest::handle_op>::of({
          FileModelTest::handle_op::tell(), FileModelTest::handle_op::writeat(
                                                INT64_C(20),
                                                std::string(
                                                    "\310\377\n\310\000", 5)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::fromend(INT64_C(21)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::line(), FileModelTest::handle_op::line(),
          FileModelTest::handle_op::write("\377"),
          FileModelTest::handle_op::to(INT64_C(44)),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::fromend(INT64_C(42)),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::put(INT64_C(561)),
          FileModelTest::handle_op::nextat(INT64_C(26)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::put(INT64_C(676)),
          FileModelTest::handle_op::takeat(INT64_C(3), INT64_C(0)),
          FileModelTest::handle_op::write(std::string("\nc\310\000\377", 5)),
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::to(INT64_C(37)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::put(INT64_C(699)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::to(INT64_C(14)),
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::write("olcl"),
          FileModelTest::handle_op::line(), FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::write("\310"),
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::nextat(INT64_C(14)),
          FileModelTest::handle_op::fromend(INT64_C(35)),
          FileModelTest::handle_op::to(INT64_C(0)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::takeat(INT64_C(31), INT64_C(0)),
          FileModelTest::handle_op::writeat(INT64_C(8), "yc\377"),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::fromend(INT64_C(41)),
          FileModelTest::handle_op::peek(), FileModelTest::handle_op::peek(),
          FileModelTest::handle_op::fromend(INT64_C(35)),
          FileModelTest::handle_op::fromend(INT64_C(40)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::next(), FileModelTest::handle_op::length(),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::write("\n\ng\310"),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::write("\377\n\310"),
          FileModelTest::handle_op::put(INT64_C(145)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::takeat(INT64_C(1), INT64_C(0)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::write(""),
          FileModelTest::handle_op::to(INT64_C(4)),
          FileModelTest::handle_op::tell(), FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::write(std::string("\377\000y", 3)),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::next(), FileModelTest::handle_op::next(),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::back(INT64_C(0)),
          FileModelTest::handle_op::next(),
          FileModelTest::handle_op::takeat(INT64_C(0), INT64_C(0)),
          FileModelTest::handle_op::write("\n"),
          FileModelTest::handle_op::put(INT64_C(235)),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::put(INT64_C(179)),
          FileModelTest::handle_op::takeat(INT64_C(9), INT64_C(0)),
          FileModelTest::handle_op::putat(INT64_C(4), INT64_C(307)),
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::to(INT64_C(9)),
          FileModelTest::handle_op::peek(), FileModelTest::handle_op::peek(),
          FileModelTest::handle_op::writeat(INT64_C(31),
                                            std::string("\000\n\310\n\310", 5)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::takeat(INT64_C(6), INT64_C(0)),
          FileModelTest::handle_op::fromend(INT64_C(9)),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::put(INT64_C(600)),
          FileModelTest::handle_op::fromend(INT64_C(15)),
          FileModelTest::handle_op::peek(),
          FileModelTest::handle_op::takeat(INT64_C(10), INT64_C(0)),
          FileModelTest::handle_op::to(INT64_C(1)),
          FileModelTest::handle_op::line(),
          FileModelTest::handle_op::put(INT64_C(699)),
          FileModelTest::handle_op::nextat(INT64_C(15)),
          FileModelTest::handle_op::length(),
          FileModelTest::handle_op::putat(INT64_C(24), INT64_C(130)),
          FileModelTest::handle_op::forward(INT64_C(0)),
          FileModelTest::handle_op::write("\377\377s"),
          FileModelTest::handle_op::write("xc\n"),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::take(INT64_C(0)),
          FileModelTest::handle_op::tell(),
          FileModelTest::handle_op::putat(INT64_C(40), INT64_C(126)),
          FileModelTest::handle_op::peek(),
          FileModelTest::handle_op::to(INT64_C(9)),
          FileModelTest::handle_op::nextat(INT64_C(10)),
          FileModelTest::handle_op::nextat(INT64_C(43)),
          FileModelTest::handle_op::takeat(INT64_C(34), INT64_C(0))});
  [[gnu::used]] static inline const List<FileModelTest::answer> appending_answers =
      List<FileModelTest::answer>::of({
          FileModelTest::answer::number(std::make_optional<int64_t>(INT64_C(0))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(std::make_optional<std::string>(
              std::string("ree and the rest\310\377"))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string("\310\000", 2))),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(33))),
          FileModelTest::answer::did(false), FileModelTest::answer::number(
                                                 std::make_optional<int64_t>(
                                                     INT64_C(33))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(116))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(40))),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(14))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::bytes(std::make_optional<std::string>(
              std::string(" and the rest\310\377"))),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(
                                                        "\310\000\3771\244",
                                                        5))),
          FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(45))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(46))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(32))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string("one"))),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(10))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(10))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(116))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(49))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(57))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(std::make_optional<int64_t>(INT64_C(4))),
          FileModelTest::answer::number(std::make_optional<int64_t>(INT64_C(4))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(57))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(std::optional<int64_t>()),
          FileModelTest::answer::number(std::optional<int64_t>()),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(60))),
          FileModelTest::answer::did(true),
          FileModelTest::answer::number(std::optional<int64_t>()),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(62))),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(63))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(116))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(116))),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(""))),
          FileModelTest::answer::bytes(std::make_optional<std::string>(
              std::string("three and the rest\310\377"))),
          FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(200))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string("ne"))),
          FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(97))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(71))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(78))),
          FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(126))),
          FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(104))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(99))),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string("")))});
  [[gnu::used]] static inline const List<FileModelTest::path_op> paths = List<
      FileModelTest::path_op>::of({
      FileModelTest::path_op::size(2),
      FileModelTest::path_op::resize(2, INT64_C(16)),
      FileModelTest::path_op::Delete_(2, INT64_C(24), INT64_C(1)),
      FileModelTest::path_op::copy(0, 2), FileModelTest::path_op::append(2, ""),
      FileModelTest::path_op::insert(0, INT64_C(2), "\n\377y\310"),
      FileModelTest::path_op::exists(2), FileModelTest::path_op::size(2),
      FileModelTest::path_op::read(0), FileModelTest::path_op::remove(2),
      FileModelTest::path_op::insert(2, INT64_C(10),
                                     std::string("g\000\377", 3)),
      FileModelTest::path_op::Delete_(1, INT64_C(0), INT64_C(1)),
      FileModelTest::path_op::read(2), FileModelTest::path_op::read(0),
      FileModelTest::path_op::Delete_(0, INT64_C(29), INT64_C(3)),
      FileModelTest::path_op::read(0), FileModelTest::path_op::copy(1, 0),
      FileModelTest::path_op::Delete_(0, INT64_C(25), INT64_C(5)),
      FileModelTest::path_op::remove(0), FileModelTest::path_op::read(2),
      FileModelTest::path_op::overwrite(0, std::string("ju\n\000", 4)),
      FileModelTest::path_op::exists(1), FileModelTest::path_op::rename(0, 0),
      FileModelTest::path_op::append(0,
                                     std::string("p\nd\310\000\nk\n\000", 9)),
      FileModelTest::path_op::insert(2, INT64_C(15),
                                     std::string("\000\310\000\nz\neul", 9)),
      FileModelTest::path_op::read(0),
      FileModelTest::path_op::insert(0, INT64_C(16), "ul\310\377\310kf\377"),
      FileModelTest::path_op::rename(2, 0), FileModelTest::path_op::insert(
                                                2, INT64_C(17),
                                                std::string(
                                                    "\377b\377\000\nxvu\n", 9)),
      FileModelTest::path_op::remove(1), FileModelTest::path_op::insert(
                                             2, INT64_C(10),
                                             std::string(
                                                 "u\n\000c\n\377\nc\000\377\377",
                                                 11)),
      FileModelTest::path_op::size(1),
      FileModelTest::path_op::Delete_(2, INT64_C(12), INT64_C(2)),
      FileModelTest::path_op::resize(0, INT64_C(26)),
      FileModelTest::path_op::copy(2, 0),
      FileModelTest::path_op::Delete_(0, INT64_C(4), INT64_C(9)),
      FileModelTest::path_op::insert(0, INT64_C(15),
                                     std::string("m\000\377\000j\377", 6)),
      FileModelTest::path_op::rename(1, 2),
      FileModelTest::path_op::rename(2, 2),
      FileModelTest::path_op::overwrite(2, "zo\310j\nclk"),
      FileModelTest::path_op::insert(
          0, INT64_C(27), std::string("\310uf\000m\n\310\377y\n", 10)),
      FileModelTest::path_op::exists(1), FileModelTest::path_op::size(0),
      FileModelTest::path_op::exists(1), FileModelTest::path_op::insert(
                                             0, INT64_C(5),
                                             std::string(
                                                 "\000\310\310\310g\310", 6)),
      FileModelTest::path_op::rename(2, 0),
      FileModelTest::path_op::insert(0, INT64_C(25), "z\377\n"),
      FileModelTest::path_op::insert(
          2, INT64_C(17), std::string("\000\377l\310\377vu\377\377l\310", 11)),
      FileModelTest::path_op::exists(1), FileModelTest::path_op::insert(
                                             1, INT64_C(10),
                                             std::string(
                                                 "\377\377l\310\000\310\000hd\310",
                                                 10)),
      FileModelTest::path_op::copy(2, 1),
      FileModelTest::path_op::resize(0, INT64_C(13)),
      FileModelTest::path_op::rename(2, 0), FileModelTest::path_op::read(2),
      FileModelTest::path_op::insert(1, INT64_C(18),
                                     std::string("\000\310", 2)),
      FileModelTest::path_op::append(2, "\377\naw"),
      FileModelTest::path_op::size(2),
      FileModelTest::path_op::resize(1, INT64_C(28)),
      FileModelTest::path_op::read(2), FileModelTest::path_op::rename(0, 1),
      FileModelTest::path_op::Delete_(1, INT64_C(0), INT64_C(8)),
      FileModelTest::path_op::rename(0, 1),
      FileModelTest::path_op::Delete_(0, INT64_C(25), INT64_C(6)),
      FileModelTest::path_op::read(1), FileModelTest::path_op::exists(1),
      FileModelTest::path_op::resize(0, INT64_C(0)),
      FileModelTest::path_op::exists(2), FileModelTest::path_op::exists(2),
      FileModelTest::path_op::read(0), FileModelTest::path_op::copy(2, 2),
      FileModelTest::path_op::read(2), FileModelTest::path_op::append(
                                           0,
                                           std::string(
                                               "\377\310\000\000\nu\310\n\n\377",
                                               10)),
      FileModelTest::path_op::Delete_(0, INT64_C(22), INT64_C(7)),
      FileModelTest::path_op::remove(1), FileModelTest::path_op::copy(0, 2),
      FileModelTest::path_op::read(0),
      FileModelTest::path_op::insert(2, INT64_C(25), "\310gm"),
      FileModelTest::path_op::insert(1, INT64_C(26), "\377"),
      FileModelTest::path_op::resize(0, INT64_C(16)),
      FileModelTest::path_op::append(0, "\377bf\310\377m"),
      FileModelTest::path_op::exists(1), FileModelTest::path_op::insert(
                                             1, INT64_C(5),
                                             std::string(
                                                 "\377\310\377\310\000i\n\377g",
                                                 9)),
      FileModelTest::path_op::rename(1, 2), FileModelTest::path_op::append(
                                                1,
                                                std::string(
                                                    "\377gi\n\377\000\n\310\n",
                                                    9)),
      FileModelTest::path_op::insert(0, INT64_C(26), "up\n\377\nc"),
      FileModelTest::path_op::overwrite(1,
                                        std::string("\310\n\n\310\000\nig", 8)),
      FileModelTest::path_op::copy(2, 0), FileModelTest::path_op::insert(
                                              0, INT64_C(28),
                                              std::string("g\310za\n\310\n\000",
                                                          8)),
      FileModelTest::path_op::resize(2, INT64_C(1)),
      FileModelTest::path_op::Delete_(0, INT64_C(24), INT64_C(1)),
      FileModelTest::path_op::exists(2), FileModelTest::path_op::rename(1, 2),
      FileModelTest::path_op::Delete_(0, INT64_C(7), INT64_C(5)),
      FileModelTest::path_op::resize(2, INT64_C(23)),
      FileModelTest::path_op::overwrite(2, "ix\310b"),
      FileModelTest::path_op::size(2),
      FileModelTest::path_op::insert(1, INT64_C(14), "\377gu\377\310\377"),
      FileModelTest::path_op::read(0),
      FileModelTest::path_op::resize(2, INT64_C(0)),
      FileModelTest::path_op::copy(1, 2), FileModelTest::path_op::read(2),
      FileModelTest::path_op::resize(0, INT64_C(23)),
      FileModelTest::path_op::copy(0, 2), FileModelTest::path_op::insert(
                                              1, INT64_C(5),
                                              std::string("\377\000g\310", 4)),
      FileModelTest::path_op::append(2, "yrt"),
      FileModelTest::path_op::remove(1), FileModelTest::path_op::read(0),
      FileModelTest::path_op::remove(1), FileModelTest::path_op::read(2),
      FileModelTest::path_op::size(2),
      FileModelTest::path_op::overwrite(1, std::string("xpil\000\377h", 7)),
      FileModelTest::path_op::size(1), FileModelTest::path_op::copy(2, 0),
      FileModelTest::path_op::Delete_(0, INT64_C(27), INT64_C(1)),
      FileModelTest::path_op::copy(2, 0), FileModelTest::path_op::append(
                                              1,
                                              std::string(
                                                  "\n\000\310d\310\000\000\310\377s",
                                                  10)),
      FileModelTest::path_op::remove(0),
      FileModelTest::path_op::overwrite(1, "\310\377s\n"),
      FileModelTest::path_op::overwrite(2, "\377y\310p\310\n"),
      FileModelTest::path_op::insert(0, INT64_C(6),
                                     std::string("\000s\000\377\000", 5)),
      FileModelTest::path_op::Delete_(0, INT64_C(28), INT64_C(2)),
      FileModelTest::path_op::exists(2), FileModelTest::path_op::size(2),
      FileModelTest::path_op::size(2), FileModelTest::path_op::exists(0),
      FileModelTest::path_op::insert(2, INT64_C(19), "\n"),
      FileModelTest::path_op::insert(
          0, INT64_C(16), std::string("\000\nv\310\377c\310\377\377\nb", 11)),
      FileModelTest::path_op::size(2),
      FileModelTest::path_op::overwrite(1, "\377\377\nb\310erwo"),
      FileModelTest::path_op::Delete_(1, INT64_C(13), INT64_C(11)),
      FileModelTest::path_op::Delete_(2, INT64_C(17), INT64_C(7)),
      FileModelTest::path_op::Delete_(0, INT64_C(15), INT64_C(4)),
      FileModelTest::path_op::rename(2, 1),
      FileModelTest::path_op::rename(2, 2), FileModelTest::path_op::read(0),
      FileModelTest::path_op::read(2), FileModelTest::path_op::insert(
                                           0, INT64_C(26),
                                           std::string("\377\nb\310\000g\000",
                                                       7)),
      FileModelTest::path_op::Delete_(0, INT64_C(25), INT64_C(9)),
      FileModelTest::path_op::copy(1, 0),
      FileModelTest::path_op::resize(2, INT64_C(24)),
      FileModelTest::path_op::size(1),
      FileModelTest::path_op::overwrite(2, std::string("\310\377\000\310", 4)),
      FileModelTest::path_op::size(2),
      FileModelTest::path_op::append(1, "h\310\n"),
      FileModelTest::path_op::read(1), FileModelTest::path_op::rename(1, 1),
      FileModelTest::path_op::overwrite(1, "\n\377"),
      FileModelTest::path_op::read(2), FileModelTest::path_op::remove(2),
      FileModelTest::path_op::remove(2),
      FileModelTest::path_op::Delete_(2, INT64_C(16), INT64_C(4)),
      FileModelTest::path_op::size(0), FileModelTest::path_op::remove(1),
      FileModelTest::path_op::overwrite(
          2, std::string("ijv\310\n\000hy\n\n\310", 11)),
      FileModelTest::path_op::read(0),
      FileModelTest::path_op::overwrite(1, "y\n\n\310\310\377k\n\n"),
      FileModelTest::path_op::insert(0, INT64_C(23), "rym"),
      FileModelTest::path_op::resize(2, INT64_C(4)),
      FileModelTest::path_op::insert(0, INT64_C(11), "\n"),
      FileModelTest::path_op::overwrite(2, std::string("d\377k\000t", 5)),
      FileModelTest::path_op::read(0), FileModelTest::path_op::rename(1, 0),
      FileModelTest::path_op::read(2), FileModelTest::path_op::copy(0, 2),
      FileModelTest::path_op::append(1, std::string("co\000iq\377is", 8)),
      FileModelTest::path_op::overwrite(0, "\n\ni\377"),
      FileModelTest::path_op::insert(2, INT64_C(10),
                                     std::string("sn\000\n\377\nx\310", 8)),
      FileModelTest::path_op::rename(0, 1), FileModelTest::path_op::exists(0),
      FileModelTest::path_op::read(2), FileModelTest::path_op::rename(0, 2),
      FileModelTest::path_op::rename(1, 0), FileModelTest::path_op::read(2),
      FileModelTest::path_op::append(
          2, std::string("\n\310\377ln\377\000\no\n", 10)),
      FileModelTest::path_op::overwrite(
          0, std::string("oo\377em\ngc\377\000\000", 11)),
      FileModelTest::path_op::append(2, "\no\n\n\377"),
      FileModelTest::path_op::overwrite(0, ""),
      FileModelTest::path_op::exists(1), FileModelTest::path_op::read(0),
      FileModelTest::path_op::remove(1), FileModelTest::path_op::insert(
                                             0, INT64_C(29),
                                             std::string(
                                                 "\377\310\nr\377g\000ol", 9)),
      FileModelTest::path_op::insert(
          1, INT64_C(3), std::string("\000\310\377\n\377\000ra\000\n\n", 11)),
      FileModelTest::path_op::resize(1, INT64_C(1)),
      FileModelTest::path_op::Delete_(1, INT64_C(4), INT64_C(1)),
      FileModelTest::path_op::append(2, ""),
      FileModelTest::path_op::insert(1, INT64_C(6), ""),
      FileModelTest::path_op::Delete_(1, INT64_C(21), INT64_C(2)),
      FileModelTest::path_op::insert(1, INT64_C(25), std::string("\000", 1)),
      FileModelTest::path_op::exists(2), FileModelTest::path_op::rename(0, 1),
      FileModelTest::path_op::overwrite(0, std::string("\000", 1)),
      FileModelTest::path_op::remove(1), FileModelTest::path_op::overwrite(
                                             1,
                                             std::string(
                                                 "\000e\377\n\310yi\000y\377",
                                                 10)),
      FileModelTest::path_op::resize(1, INT64_C(5)),
      FileModelTest::path_op::read(2),
      FileModelTest::path_op::insert(0, INT64_C(22), ""),
      FileModelTest::path_op::exists(2), FileModelTest::path_op::exists(0),
      FileModelTest::path_op::insert(0, INT64_C(14),
                                     std::string("\000wu\310\377xk\377\n", 9)),
      FileModelTest::path_op::overwrite(
          1, std::string("\377\377\000y\377h\000\310\n", 9)),
      FileModelTest::path_op::insert(2, INT64_C(17), "\377\n\310\n"),
      FileModelTest::path_op::size(1),
      FileModelTest::path_op::insert(1, INT64_C(18), "vb\310\n\377\n"),
      FileModelTest::path_op::insert(2, INT64_C(23), "\ni\nvfh"),
      FileModelTest::path_op::Delete_(0, INT64_C(28), INT64_C(11)),
      FileModelTest::path_op::append(2, "\377\n"),
      FileModelTest::path_op::overwrite(2, "\n\ncf"),
      FileModelTest::path_op::Delete_(1, INT64_C(22), INT64_C(4)),
      FileModelTest::path_op::Delete_(0, INT64_C(18), INT64_C(8)),
      FileModelTest::path_op::append(2, "\nw\n\n"),
      FileModelTest::path_op::overwrite(1, ""),
      FileModelTest::path_op::exists(2), FileModelTest::path_op::size(0),
      FileModelTest::path_op::insert(
          1, INT64_C(3), std::string("x\310\310blu\000\310\377\000", 10)),
      FileModelTest::path_op::remove(0),
      FileModelTest::path_op::Delete_(2, INT64_C(1), INT64_C(3)),
      FileModelTest::path_op::read(0), FileModelTest::path_op::overwrite(
                                           2, std::string(
                                                  "g\000\ns\310zf\000\000", 9)),
      FileModelTest::path_op::resize(1, INT64_C(18)),
      FileModelTest::path_op::insert(
          1, INT64_C(22), std::string("\000\000\n\377\nfn\310\377", 9)),
      FileModelTest::path_op::overwrite(
          1, std::string("e\000\000\000\000\377\310n", 8)),
      FileModelTest::path_op::resize(1, INT64_C(29)),
      FileModelTest::path_op::read(2),
      FileModelTest::path_op::append(
          2, std::string("\310\n\377\nv\377\310ndt\000", 11)),
      FileModelTest::path_op::insert(0, INT64_C(23), ""),
      FileModelTest::path_op::remove(2),
      FileModelTest::path_op::overwrite(1, std::string("g\310f\377wt\000", 7)),
      FileModelTest::path_op::remove(0),
      FileModelTest::path_op::overwrite(2, "\377o"),
      FileModelTest::path_op::copy(2, 0), FileModelTest::path_op::exists(0),
      FileModelTest::path_op::append(
          2, std::string("\n\310\000r\310\310v\000i\000", 10)),
      FileModelTest::path_op::remove(1),
      FileModelTest::path_op::Delete_(0, INT64_C(22), INT64_C(11)),
      FileModelTest::path_op::resize(2, INT64_C(14)),
      FileModelTest::path_op::insert(2, INT64_C(19),
                                     "\310\310\310\310\310\377\377\310\310x"),
      FileModelTest::path_op::resize(1, INT64_C(12)),
      FileModelTest::path_op::copy(2, 0),
      FileModelTest::path_op::append(0, "\310\n\310"),
      FileModelTest::path_op::exists(2),
      FileModelTest::path_op::insert(0, INT64_C(23), ""),
      FileModelTest::path_op::Delete_(0, INT64_C(0), INT64_C(4)),
      FileModelTest::path_op::Delete_(2, INT64_C(17), INT64_C(10)),
      FileModelTest::path_op::Delete_(0, INT64_C(13), INT64_C(9)),
      FileModelTest::path_op::remove(0), FileModelTest::path_op::remove(0),
      FileModelTest::path_op::read(0),
      FileModelTest::path_op::overwrite(
          2, std::string("o\377\000s\000\000jyq\310\310", 11)),
      FileModelTest::path_op::insert(1, INT64_C(9),
                                     std::string("\n\377\000\000", 4)),
      FileModelTest::path_op::Delete_(1, INT64_C(28), INT64_C(7))});
  [[gnu::used]] static inline const List<FileModelTest::answer> paths_answers =
      List<FileModelTest::answer>::of({
          FileModelTest::answer::number(std::optional<int64_t>()),
          FileModelTest::answer::did(false), FileModelTest::answer::did(false),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::number(std::make_optional<int64_t>(INT64_C(0))),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::did(false),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::did(false),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::did(false), FileModelTest::answer::did(false),
          FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false), FileModelTest::answer::bytes(
                                                 std::make_optional<std::string>(
                                                     std::string(
                                                         "ju\n\000p\nd\310\000\nk\n\000",
                                                         13))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false),
          FileModelTest::answer::number(std::optional<int64_t>()),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(37))),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false), FileModelTest::answer::did(false),
          FileModelTest::answer::did(false), FileModelTest::answer::did(false),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::number(std::make_optional<int64_t>(INT64_C(4))),
          FileModelTest::answer::did(false), FileModelTest::answer::bytes(
                                                 std::make_optional<std::string>(
                                                     std::string("\377\naw"))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false), FileModelTest::answer::did(false),
          FileModelTest::answer::bytes(std::make_optional<std::string>(
              std::string("\000\000\000\000\000", 5))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::did(false), FileModelTest::answer::bytes(
                                                 std::make_optional<std::string>(
                                                     std::string("\377\naw"))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(std::make_optional<std::string>(
              std::string("\377\310\000\000\nu\310\n\n\377", 10))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false), FileModelTest::answer::did(false),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(4))),
          FileModelTest::answer::did(false), FileModelTest::answer::bytes(
                                                 std::make_optional<std::string>(
                                                     std::string(
                                                         "\377\310\000\000\nu\310\000\000\000\000\000\000\000\000\000\000\000\000\310gmg\310za\n\310\n\000",
                                                         30))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::bytes(
              std::make_optional<std::string>(std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(
                                                        "\377\310\000\000\nu\310\000\000\000\000\000\000\000\000\000\000\000\000\310gmg",
                                                        23))),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(
                                                        "\377\310\000\000\nu\310\000\000\000\000\000\000\000\000\000\000\000\000\310gmgyrt",
                                                        26))),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(26))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(7))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::number(std::make_optional<int64_t>(INT64_C(6))),
          FileModelTest::answer::number(std::make_optional<int64_t>(INT64_C(6))),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false), FileModelTest::answer::number(
                                                 std::make_optional<int64_t>(
                                                     INT64_C(20))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::did(false), FileModelTest::answer::did(false),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(17))),
          FileModelTest::answer::did(true), FileModelTest::answer::number(
                                                std::make_optional<int64_t>(
                                                    INT64_C(4))),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(
                                                        "\377y\310p\310\n\000\000\000\000\000\000\000\000\000\000\000h\310\n",
                                                        20))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(std::make_optional<std::string>(
              std::string("\310\377\000\310", 4))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false), FileModelTest::answer::number(
                                                 std::make_optional<int64_t>(
                                                     INT64_C(17))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(std::make_optional<std::string>(
              std::string(
                  "\377y\310p\310\n\000\000\000\000\000\000\000\000\000\000\000",
                  17))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(
                                                        "\377y\310p\310\n\000\000\000\000\000\n\000\000\000\000\000\000\000\000\000\000\000\000rym",
                                                        27))),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string("d\377k\000t",
                                                                5))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::bytes(std::make_optional<std::string>(
              std::string("y\n\n\310\310\377k\n\n\000sn\000\n\377\nx\310",
                          18))),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(std::make_optional<std::string>(
              std::string("y\n\n\310\310\377k\n\n\000sn\000\n\377\nx\310",
                          18))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false), FileModelTest::answer::bytes(
                                                 std::make_optional<std::string>(
                                                     std::string(""))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false), FileModelTest::answer::did(false),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::did(false), FileModelTest::answer::did(false),
          FileModelTest::answer::did(false), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::bytes(
                                                std::make_optional<std::string>(
                                                    std::string(
                                                        "y\n\n\310\310\377k\n\n\000sn\000\n\377\nx\310\n\310\377ln\377\000\no\n\no\n\n\377",
                                                        33))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(std::make_optional<int64_t>(INT64_C(9))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::number(
              std::make_optional<int64_t>(INT64_C(18))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(std::make_optional<std::string>(
              std::string("g\000\ns\310zf\000\000", 9))),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true), FileModelTest::answer::did(true),
          FileModelTest::answer::did(true),
          FileModelTest::answer::bytes(std::optional<std::string>()),
          FileModelTest::answer::did(true), FileModelTest::answer::did(false),
          FileModelTest::answer::did(false)});

  /// Whether the real files answer a script as the model does; else, how many
  /// answers are the same.
  template <typename F>
  static std::optional<uint64_t>
  replay(F &&open, const std::string &path,
         const List<FileModelTest::handle_op> &ops,
         const List<FileModelTest::answer> &expected) {
    uint64_t n = FileModelTest::on_start<uint64_t>(
        open, path, 0,
        [=, expected = expected, ops = ops](
            const std::shared_ptr<std::fstream> &f) {
          return FileModelTest::agreeing_on_handle(f, ops, expected, 0);
        });
    return n == ops.length() ? std::optional<uint64_t>()
                             : std::make_optional<uint64_t>(n);
  }

  static std::optional<uint64_t> replay_editing(const std::string &path);
  static std::optional<uint64_t> replay_reading(const std::string &path);
  static std::optional<uint64_t> replay_appending(const std::string &path);
  static std::optional<uint64_t> replay_paths(const std::string &dir);
  /// Of many blocks.
  static bool insert_in(const std::string &path, int64_t n,
                        const std::string &s);
  static bool delete_in(const std::string &path, int64_t n, int64_t count);
};
