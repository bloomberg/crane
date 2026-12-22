#pragma once
/// @file
/// The model of folders (`Model.Dir`) against the C++ that performs the same
/// operations: a script of pseudo-random operations on a few paths, written in
/// many ways, whose answers the model computes here, is run again on a real
/// file system by the extracted program, which compares what each answers.

#include "crane_fn.h"
#include "small_vector.h"
#include <algorithm>
#include <atomic>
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
#include <utility>
#include <variant>

struct Bool {
  static bool eqb(bool b1, bool b2);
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

struct ListDef {
  template <typename A> static A nth(uint64_t n, const List<A> &l, A default_);
};

struct DirModelTest {
  struct answer {
    // TYPES
    struct Did {
      bool b;
    };

    struct Number {
      std::optional<int64_t> n;
    };

    struct Text {
      std::string s;
    };

    struct Names {
      List<std::string> l;
    };

    struct Nothing {};

    using variant_t = std::variant<Did, Number, Text, Names, Nothing>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    answer() {}

    explicit answer(Did _v) : v_(std::move(_v)) {}

    explicit answer(Number _v) : v_(std::move(_v)) {}

    explicit answer(Text _v) : v_(std::move(_v)) {}

    explicit answer(Names _v) : v_(std::move(_v)) {}

    explicit answer(Nothing _v) : v_(_v) {}

    static answer did(bool b) { return answer(Did{b}); }

    static answer number(std::optional<int64_t> n) { return answer(Number{n}); }

    static answer text(std::string s) { return answer(Text{std::move(s)}); }

    static answer names(List<std::string> l) {
      return answer(Names{std::move(l)});
    }

    static answer nothing() { return answer(Nothing{}); }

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
      } else if (std::holds_alternative<Text>(this->v())) {
        const auto &[x] = std::get<Text>(this->v());
        if (std::holds_alternative<Text>(b.v())) {
          const auto &[y] = std::get<Text>(b.v());
          return same_text(std::string_view{x}, std::string_view{y});
        } else {
          return false;
        }
      } else if (std::holds_alternative<Names>(this->v())) {
        const auto &[x] = std::get<Names>(this->v());
        if (std::holds_alternative<Names>(b.v())) {
          const auto &[y] = std::get<Names>(b.v());
          return same_texts(x, y);
        } else {
          return false;
        }
      } else {
        if (std::holds_alternative<Nothing>(b.v())) {
          return true;
        } else {
          return false;
        }
      }
    }
  };

  static bool same_text(std::string_view a, std::string_view b);
  static bool same_texts(const List<std::string> &a,
                         const List<std::string> &b);
  static List<std::string> put_in_order(const std::string &x,
                                        const List<std::string> &l);
  static List<std::string> in_order(const List<std::string> &l);
  /// @p s with `@` for @p root where it starts with that: where the script runs
  /// is not the model's affair.
  static std::string within_root(std::string_view root, std::string s);

  struct op {
    // TYPES
    struct MakeFolder {
      std::string p;
    };

    struct RemoveFolder {
      std::string p;
    };

    struct Entries {
      std::string p;
    };

    struct Canon {
      std::string p;
    };

    struct Rel {
      std::string p;
    };

    struct Abs {
      std::string p;
    };

    struct IsFolder {
      std::string p;
    };

    struct IsFile {
      std::string p;
    };

    struct Exists_ {
      std::string p;
    };

    struct Write_ {
      std::string p;
      std::string s;
    };

    struct Append_ {
      std::string p;
      std::string s;
    };

    struct Read_ {
      std::string p;
    };

    struct Remove_ {
      std::string p;
    };

    struct Rename_ {
      std::string p;
      std::string q;
    };

    struct Copy_ {
      std::string p;
      std::string q;
    };

    struct Size {
      std::string p;
    };

    struct New_ {
      std::string p;
    };

    struct Open_ {
      std::string p;
    };

    struct TryEntries {
      std::string p;
    };

    struct TryCanon {
      std::string p;
    };

    struct TryRel {
      std::string p;
    };

    struct TryAbs {
      std::string p;
    };

    struct TryHere {};

    struct TryWrite {
      std::string p;
      std::string s;
    };

    struct TryAppend {
      std::string p;
      std::string s;
    };

    struct TryRead {
      std::string p;
    };

    struct TryRemove {
      std::string p;
    };

    using variant_t = std::variant<
        MakeFolder, RemoveFolder, Entries, Canon, Rel, Abs, IsFolder, IsFile,
        Exists_, Write_, Append_, Read_, Remove_, Rename_, Copy_, Size, New_,
        Open_, TryEntries, TryCanon, TryRel, TryAbs, TryHere, TryWrite,
        TryAppend, TryRead, TryRemove>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    op() {}

    explicit op(MakeFolder _v) : v_(std::move(_v)) {}

    explicit op(RemoveFolder _v) : v_(std::move(_v)) {}

    explicit op(Entries _v) : v_(std::move(_v)) {}

    explicit op(Canon _v) : v_(std::move(_v)) {}

    explicit op(Rel _v) : v_(std::move(_v)) {}

    explicit op(Abs _v) : v_(std::move(_v)) {}

    explicit op(IsFolder _v) : v_(std::move(_v)) {}

    explicit op(IsFile _v) : v_(std::move(_v)) {}

    explicit op(Exists_ _v) : v_(std::move(_v)) {}

    explicit op(Write_ _v) : v_(std::move(_v)) {}

    explicit op(Append_ _v) : v_(std::move(_v)) {}

    explicit op(Read_ _v) : v_(std::move(_v)) {}

    explicit op(Remove_ _v) : v_(std::move(_v)) {}

    explicit op(Rename_ _v) : v_(std::move(_v)) {}

    explicit op(Copy_ _v) : v_(std::move(_v)) {}

    explicit op(Size _v) : v_(std::move(_v)) {}

    explicit op(New_ _v) : v_(std::move(_v)) {}

    explicit op(Open_ _v) : v_(std::move(_v)) {}

    explicit op(TryEntries _v) : v_(std::move(_v)) {}

    explicit op(TryCanon _v) : v_(std::move(_v)) {}

    explicit op(TryRel _v) : v_(std::move(_v)) {}

    explicit op(TryAbs _v) : v_(std::move(_v)) {}

    explicit op(TryHere _v) : v_(_v) {}

    explicit op(TryWrite _v) : v_(std::move(_v)) {}

    explicit op(TryAppend _v) : v_(std::move(_v)) {}

    explicit op(TryRead _v) : v_(std::move(_v)) {}

    explicit op(TryRemove _v) : v_(std::move(_v)) {}

    static op makefolder(std::string p) { return op(MakeFolder{std::move(p)}); }

    static op removefolder(std::string p) {
      return op(RemoveFolder{std::move(p)});
    }

    static op entries(std::string p) { return op(Entries{std::move(p)}); }

    static op canon(std::string p) { return op(Canon{std::move(p)}); }

    static op rel(std::string p) { return op(Rel{std::move(p)}); }

    static op abs(std::string p) { return op(Abs{std::move(p)}); }

    static op isfolder(std::string p) { return op(IsFolder{std::move(p)}); }

    static op isfile(std::string p) { return op(IsFile{std::move(p)}); }

    static op exists_(std::string p) { return op(Exists_{std::move(p)}); }

    static op write_(std::string p, std::string s) {
      return op(Write_{std::move(p), std::move(s)});
    }

    static op append_(std::string p, std::string s) {
      return op(Append_{std::move(p), std::move(s)});
    }

    static op read_(std::string p) { return op(Read_{std::move(p)}); }

    static op remove_(std::string p) { return op(Remove_{std::move(p)}); }

    static op rename_(std::string p, std::string q) {
      return op(Rename_{std::move(p), std::move(q)});
    }

    static op copy_(std::string p, std::string q) {
      return op(Copy_{std::move(p), std::move(q)});
    }

    static op size(std::string p) { return op(Size{std::move(p)}); }

    static op new_(std::string p) { return op(New_{std::move(p)}); }

    static op open_(std::string p) { return op(Open_{std::move(p)}); }

    static op tryentries(std::string p) { return op(TryEntries{std::move(p)}); }

    static op trycanon(std::string p) { return op(TryCanon{std::move(p)}); }

    static op tryrel(std::string p) { return op(TryRel{std::move(p)}); }

    static op tryabs(std::string p) { return op(TryAbs{std::move(p)}); }

    static op tryhere() { return op(TryHere{}); }

    static op trywrite(std::string p, std::string s) {
      return op(TryWrite{std::move(p), std::move(s)});
    }

    static op tryappend(std::string p, std::string s) {
      return op(TryAppend{std::move(p), std::move(s)});
    }

    static op tryread(std::string p) { return op(TryRead{std::move(p)}); }

    static op tryremove(std::string p) { return op(TryRemove{std::move(p)}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    answer do_op() const {
      if (std::holds_alternative<MakeFolder>(this->v())) {
        const auto &[p] = std::get<MakeFolder>(this->v());
        std::error_code ec;
        std::filesystem::create_directories(p, ec);
        bool b = !ec;
        return answer::did(b);
      } else if (std::holds_alternative<RemoveFolder>(this->v())) {
        const auto &[p] = std::get<RemoveFolder>(this->v());
        std::error_code ec0;
        std::filesystem::remove_all(p, ec0);
        bool b = !ec0;
        return answer::did(b);
      } else if (std::holds_alternative<Entries>(this->v())) {
        const auto &[p] = std::get<Entries>(this->v());
        List<std::string> l = List<std::string>::nil();
        {
          std::error_code ec1;
          std::size_t count = 0;
          std::filesystem::directory_iterator entry(p, ec1);
          while (!ec1 && entry != std::filesystem::directory_iterator() &&
                 count < 65536) {
            l = List<std::string>::cons(entry->path().filename().string(),
                                        std::move(l));
            entry.increment(ec1);
            ++count;
          }
        }
        return answer::names(in_order(l));
      } else if (std::holds_alternative<Canon>(this->v())) {
        const auto &[p] = std::get<Canon>(this->v());
        std::error_code ec2;
        auto resolved = std::filesystem::canonical(std::string(".."), ec2);
        std::string root = ec2 ? std::string() : resolved.string();
        std::error_code ec3;
        auto resolved0 = std::filesystem::canonical(p, ec3);
        std::string s = ec3 ? std::string() : resolved0.string();
        return answer::text(within_root(std::string_view{root}, std::move(s)));
      } else if (std::holds_alternative<Rel>(this->v())) {
        const auto &[p] = std::get<Rel>(this->v());
        std::error_code ec4;
        auto whole = std::filesystem::absolute(p, ec4);
        auto resolved1 = ec4 ? std::filesystem::path()
                             : std::filesystem::relative(whole, ec4);
        std::string s = ec4 ? std::string() : resolved1.string();
        return answer::text(std::move(s));
      } else if (std::holds_alternative<Abs>(this->v())) {
        const auto &[p] = std::get<Abs>(this->v());
        std::error_code ec5;
        auto resolved2 = std::filesystem::canonical(std::string(".."), ec5);
        std::string root = ec5 ? std::string() : resolved2.string();
        std::error_code ec6;
        auto resolved3 = std::filesystem::absolute(p, ec6);
        std::string s = ec6 ? std::string() : resolved3.string();
        return answer::text(within_root(std::string_view{root}, std::move(s)));
      } else if (std::holds_alternative<IsFolder>(this->v())) {
        const auto &[p] = std::get<IsFolder>(this->v());
        std::error_code ec7;
        bool b = std::filesystem::is_directory(p, ec7);
        return answer::did(b);
      } else if (std::holds_alternative<IsFile>(this->v())) {
        const auto &[p] = std::get<IsFile>(this->v());
        std::error_code ec8;
        bool b = std::filesystem::is_regular_file(p, ec8);
        return answer::did(b);
      } else if (std::holds_alternative<Exists_>(this->v())) {
        const auto &[p] = std::get<Exists_>(this->v());
        std::error_code ec9;
        bool b = std::filesystem::exists(p, ec9);
        return answer::did(b);
      } else if (std::holds_alternative<Write_>(this->v())) {
        const auto &[p, s] = std::get<Write_>(this->v());
        {
          std::ofstream file(p);
          file << s;
        }
        std::error_code ec10;
        bool b = std::filesystem::is_regular_file(p, ec10);
        return answer::did(b);
      } else if (std::holds_alternative<Append_>(this->v())) {
        const auto &[p, s] = std::get<Append_>(this->v());
        {
          std::ofstream file0(p, std::ios::app);
          file0 << s;
        }
        std::error_code ec11;
        bool b = std::filesystem::is_regular_file(p, ec11);
        return answer::did(b);
      } else if (std::holds_alternative<Read_>(this->v())) {
        const auto &[p] = std::get<Read_>(this->v());
        std::error_code ec12;
        bool b = std::filesystem::is_regular_file(p, ec12);
        if (b) {
          std::string s;
          {
            std::ifstream file1(p);
            if (file1) {
              s.assign(std::istreambuf_iterator<char>(file1),
                       std::istreambuf_iterator<char>());
            } else {
              std::cerr << "Failed to open file " << p << '\n';
            }
          }
          return answer::text(std::move(s));
        }
        return answer::did(false);
      } else if (std::holds_alternative<Remove_>(this->v())) {
        const auto &[p] = std::get<Remove_>(this->v());
        std::error_code ec13;
        std::filesystem::remove(p, ec13);
        std::error_code ec14;
        bool b = std::filesystem::exists(p, ec14);
        return answer::did(b);
      } else if (std::holds_alternative<Rename_>(this->v())) {
        const auto &[p, q] = std::get<Rename_>(this->v());
        std::error_code ec15;
        std::filesystem::rename(p, q, ec15);
        bool b = !ec15;
        return answer::did(b);
      } else if (std::holds_alternative<Copy_>(this->v())) {
        const auto &[p, q] = std::get<Copy_>(this->v());
        std::error_code ec16;
        std::filesystem::copy_file(
            p, q, std::filesystem::copy_options::overwrite_existing, ec16);
        bool b = !ec16;
        return answer::did(b);
      } else if (std::holds_alternative<Size>(this->v())) {
        const auto &[p] = std::get<Size>(this->v());
        std::error_code ec17;
        auto size = std::filesystem::file_size(p, ec17);
        std::optional<int64_t> n =
            !ec17 ? std::optional<int64_t>(static_cast<int64_t>(size))
                  : std::optional<int64_t>();
        return answer::number(n);
      } else if (std::holds_alternative<New_>(this->v())) {
        const auto &[p] = std::get<New_>(this->v());
        auto file2 = std::make_shared<std::fstream>(
            p, std::ios::binary | std::ios::in | std::ios::out |
               std::ios::trunc | std::ios::noreplace);
        std::optional<std::shared_ptr<std::fstream>> _bind_result =
            file2->is_open() ? std::optional<std::shared_ptr<std::fstream>>(
                                   file2)
                             : std::optional<std::shared_ptr<std::fstream>>();
        return close_opened(_bind_result);
      } else if (std::holds_alternative<Open_>(this->v())) {
        const auto &[p] = std::get<Open_>(this->v());
        auto file3 = std::make_shared<std::fstream>(
            p, std::ios::binary | std::ios::in | std::ios::out | std::ios::app);
        file3->seekg(0);
        std::optional<std::shared_ptr<std::fstream>> _bind_result =
            file3->is_open() ? std::optional<std::shared_ptr<std::fstream>>(
                                   file3)
                             : std::optional<std::shared_ptr<std::fstream>>();
        return close_opened(_bind_result);
      } else if (std::holds_alternative<TryEntries>(this->v())) {
        const auto &[p] = std::get<TryEntries>(this->v());
        auto entries = List<std::string>::nil();
        bool whole0 = false;
        {
          std::error_code ec18;
          std::size_t count0 = 0;
          std::filesystem::directory_iterator entry0(p, ec18);
          while (!ec18 && entry0 != std::filesystem::directory_iterator() &&
                 count0 < 65536) {
            entries = List<std::string>::cons(
                entry0->path().filename().string(), std::move(entries));
            entry0.increment(ec18);
            ++count0;
          }
          whole0 = !ec18 && entry0 == std::filesystem::directory_iterator();
        }
        std::optional<List<std::string>> l =
            whole0 ? std::optional<List<std::string>>(std::move(entries))
                   : std::optional<List<std::string>>();
        return l.has_value() ? answer::names(in_order(*l)) : answer::nothing();
      } else if (std::holds_alternative<TryCanon>(this->v())) {
        const auto &[p] = std::get<TryCanon>(this->v());
        std::error_code ec19;
        auto resolved4 = std::filesystem::canonical(std::string(".."), ec19);
        std::string root = ec19 ? std::string() : resolved4.string();
        std::error_code ec20;
        auto resolved5 = std::filesystem::canonical(p, ec20);
        std::optional<std::string> s =
            !ec20 ? std::optional<std::string>(resolved5.string())
                  : std::optional<std::string>();
        return text_within(std::string_view{root}, s);
      } else if (std::holds_alternative<TryRel>(this->v())) {
        const auto &[p] = std::get<TryRel>(this->v());
        std::error_code ec21;
        auto whole1 = std::filesystem::absolute(p, ec21);
        auto resolved6 = ec21 ? std::filesystem::path()
                              : std::filesystem::relative(whole1, ec21);
        std::optional<std::string> s =
            !ec21 ? std::optional<std::string>(resolved6.string())
                  : std::optional<std::string>();
        return text(s);
      } else if (std::holds_alternative<TryAbs>(this->v())) {
        const auto &[p] = std::get<TryAbs>(this->v());
        std::error_code ec22;
        auto resolved7 = std::filesystem::canonical(std::string(".."), ec22);
        std::string root = ec22 ? std::string() : resolved7.string();
        std::error_code ec23;
        auto resolved8 = std::filesystem::absolute(p, ec23);
        std::optional<std::string> s =
            !ec23 ? std::optional<std::string>(resolved8.string())
                  : std::optional<std::string>();
        return text_within(std::string_view{root}, s);
      } else if (std::holds_alternative<TryHere>(this->v())) {
        std::error_code ec24;
        auto resolved9 = std::filesystem::canonical(std::string(".."), ec24);
        std::string root = ec24 ? std::string() : resolved9.string();
        std::error_code ec25;
        auto dir = std::filesystem::current_path(ec25);
        std::optional<std::string> s =
            !ec25 ? std::optional<std::string>(dir.string())
                  : std::optional<std::string>();
        return text_within(std::string_view{root}, s);
      } else if (std::holds_alternative<TryWrite>(this->v())) {
        const auto &[p, s] = std::get<TryWrite>(this->v());
        std::ofstream file4(p, std::ios::binary);
        file4 << s;
        file4.close();
        bool b = !file4.fail();
        return answer::did(b);
      } else if (std::holds_alternative<TryAppend>(this->v())) {
        const auto &[p, s] = std::get<TryAppend>(this->v());
        std::ofstream file5(p, std::ios::binary | std::ios::app);
        file5 << s;
        file5.close();
        bool b = !file5.fail();
        return answer::did(b);
      } else if (std::holds_alternative<TryRead>(this->v())) {
        const auto &[p] = std::get<TryRead>(this->v());
        std::string contents;
        bool whole2 = false;
        {
          std::error_code ec26;
          std::ifstream file6(p, std::ios::binary);
          if (file6 && !std::filesystem::is_directory(p, ec26)) {
            while (file6 && contents.size() <= 16777211) {
              std::size_t size0 = contents.size();
              contents.resize(size0 + 65536);
              file6.read(contents.data() + size0, 65536);
              contents.resize(size0 + static_cast<std::size_t>(file6.gcount()));
            }
            whole2 = !file6.bad() && contents.size() <= 16777211;
          }
        }
        std::optional<std::string> s =
            whole2 ? std::optional<std::string>(std::move(contents))
                   : std::optional<std::string>();
        return text(s);
      } else {
        const auto &[p] = std::get<TryRemove>(this->v());
        std::error_code ec27;
        bool b = std::filesystem::remove(p, ec27);
        return answer::did(b);
      }
    }
  };

  static answer text(const std::optional<std::string> &s);
  static answer text_within(std::string_view root,
                            const std::optional<std::string> &s);
  /// Whether it was opened; it is closed.
  static answer
  close_opened(const std::optional<std::shared_ptr<std::fstream>> &o);
  [[gnu::used]] static inline const List<List<std::pair<op, answer>>> scripts =
      List<List<std::pair<op, answer>>>::of({
          List<std::pair<op, answer>>::of({
              std::make_pair(op::append_("a/.", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::open_("a/b/c"), answer::did(false)),
              std::make_pair(op::open_("a/"), answer::did(false)),
              std::make_pair(op::size("a/"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::entries("c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryentries("./a"), answer::nothing()),
              std::make_pair(op::trywrite("a/b/c", "x"), answer::did(false)),
              std::make_pair(op::tryremove("../home/a/b"), answer::did(false)),
              std::make_pair(op::tryentries("../home/a"), answer::nothing()),
              std::make_pair(op::copy_("", "c/../c"), answer::did(false)),
              std::make_pair(op::copy_("a/../a/b", "a/../a/b"),
                             answer::did(false)),
              std::make_pair(op::entries("a/b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("../b/c"), answer::did(true)),
              std::make_pair(op::open_("c/../c"), answer::did(false)),
              std::make_pair(op::makefolder("b/a"), answer::did(true)),
              std::make_pair(op::isfile("../b/"), answer::did(false)),
              std::make_pair(op::rename_("b", "a/./b"), answer::did(false)),
              std::make_pair(op::append_("b/c", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::isfolder(".."), answer::did(true)),
              std::make_pair(op::append_("b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::write_("a/b/../c", ""), answer::did(false)),
              std::make_pair(op::rename_("a/../a/b", "a/b/c"),
                             answer::did(false)),
              std::make_pair(op::tryrel("b"), answer::text("b")),
              std::make_pair(op::makefolder("b"), answer::did(true)),
              std::make_pair(op::exists_("a/b"), answer::did(false)),
              std::make_pair(op::trywrite("c", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::makefolder(".."), answer::did(true)),
              std::make_pair(op::trycanon("a/b/c"), answer::nothing()),
              std::make_pair(op::rename_("c", "b/c"), answer::did(true)),
              std::make_pair(op::remove_("a/.b"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::isfolder("a/b"), answer::did(false)),
              std::make_pair(op::tryappend("a/b/..", ""), answer::did(false)),
              std::make_pair(op::tryentries("../home/a"), answer::nothing()),
              std::make_pair(op::makefolder("b/c"), answer::did(false)),
              std::make_pair(op::abs("../a"), answer::text("@/home/../a")),
              std::make_pair(op::entries("a/."),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::trywrite("../b/c", ""), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryrel("../a"), answer::text("../a")),
              std::make_pair(op::open_("a/../a/b"), answer::did(false)),
              std::make_pair(op::tryremove("c"), answer::did(false)),
              std::make_pair(op::new_("./a"), answer::did(true)),
              std::make_pair(op::tryappend("...", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::read_("a/.b"), answer::did(false)),
              std::make_pair(op::tryappend("c", "x"), answer::did(true)),
              std::make_pair(op::tryremove("b/c"), answer::did(true)),
              std::make_pair(op::trycanon("a/b"), answer::nothing()),
              std::make_pair(op::open_("a//b"), answer::did(false)),
              std::make_pair(op::tryappend("../home/a", "x"),
                             answer::did(true)),
              std::make_pair(op::makefolder("./a"), answer::did(false)),
              std::make_pair(op::open_("a/b/c"), answer::did(false)),
              std::make_pair(op::read_("b/a"), answer::did(false)),
              std::make_pair(op::tryrel("a"), answer::text("a")),
              std::make_pair(op::entries("../home/a/b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("a/c"), answer::did(false)),
              std::make_pair(op::entries("a/.b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::isfolder("..."), answer::did(false)),
              std::make_pair(op::remove_("../a"), answer::did(false)),
              std::make_pair(op::tryread("a/."), answer::nothing()),
              std::make_pair(op::size("a//b"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::tryappend("a", "x"), answer::did(true)),
              std::make_pair(op::tryread("../home/a"), answer::text("xx")),
              std::make_pair(op::isfolder("a/../a/b"), answer::did(false)),
              std::make_pair(op::trywrite("a/b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::write_("a/.b", "x"), answer::did(false)),
              std::make_pair(op::rel("../home/a"), answer::text("a")),
              std::make_pair(op::tryabs("a"), answer::text("@/home/a")),
              std::make_pair(op::tryremove("a"), answer::did(true)),
              std::make_pair(op::trycanon("a"), answer::nothing()),
              std::make_pair(op::size("a/../b"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::trywrite("../b/c", "x"), answer::did(false)),
              std::make_pair(op::makefolder("a"), answer::did(true)),
              std::make_pair(op::rel("b/a"), answer::text("b/a")),
              std::make_pair(op::read_("a/.b"), answer::did(false)),
              std::make_pair(op::canon("b"), answer::text("@/home/b")),
              std::make_pair(op::canon("a/./b"), answer::text("")),
              std::make_pair(op::abs("b"), answer::text("@/home/b")),
              std::make_pair(op::exists_("a/c"), answer::did(false)),
              std::make_pair(op::makefolder("a/b/c"), answer::did(true)),
              std::make_pair(op::makefolder("c"), answer::did(false)),
              std::make_pair(op::rel("b"), answer::text("b")),
              std::make_pair(op::remove_("..."), answer::did(false)),
              std::make_pair(op::append_("../b/", ""), answer::did(false)),
              std::make_pair(op::tryread(""), answer::nothing()),
              std::make_pair(op::tryappend("b", ""), answer::did(false)),
              std::make_pair(op::canon("a/"), answer::text("@/home/a")),
              std::make_pair(op::rel("../a"), answer::text("../a")),
              std::make_pair(op::makefolder("b/a"), answer::did(true)),
              std::make_pair(op::remove_("a"), answer::did(true)),
              std::make_pair(op::rel("a/b"), answer::text("a/b")),
              std::make_pair(op::makefolder("./"), answer::did(true)),
              std::make_pair(op::canon("../home/a"), answer::text("@/home/a")),
              std::make_pair(op::exists_("a//b"), answer::did(true)),
              std::make_pair(op::new_("a/"), answer::did(false)),
              std::make_pair(op::read_("b/c"), answer::did(false)),
              std::make_pair(op::tryrel("b"), answer::text("b")),
              std::make_pair(op::canon("."), answer::text("@/home")),
              std::make_pair(op::tryread("a//b"), answer::nothing()),
              std::make_pair(op::append_(".", ""), answer::did(false)),
              std::make_pair(op::tryread("b/c"), answer::nothing()),
              std::make_pair(op::copy_("a/./b", ""), answer::did(false)),
              std::make_pair(op::trywrite("a/", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryappend("../home", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::trywrite("a/.", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryappend("..", ""), answer::did(false)),
              std::make_pair(op::read_("../a"), answer::did(false)),
              std::make_pair(op::makefolder("./a"), answer::did(true)),
              std::make_pair(op::remove_("c"), answer::did(false)),
              std::make_pair(op::entries("b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::trywrite("./", "x"), answer::did(false)),
              std::make_pair(op::isfile("a/c"), answer::did(false)),
              std::make_pair(op::rename_("../b/c", "a/.b"), answer::did(true)),
              std::make_pair(op::tryappend("a/b/c", ""), answer::did(false)),
              std::make_pair(op::canon("a/b/"), answer::text("@/home/a/b")),
              std::make_pair(op::makefolder(""), answer::did(false)),
              std::make_pair(op::tryappend("a/c", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::tryread("b/a"), answer::nothing()),
              std::make_pair(op::read_("../a"), answer::did(false)),
              std::make_pair(op::copy_("a/b/c", "a/../b"), answer::did(false)),
              std::make_pair(op::makefolder("../home/a/b"), answer::did(true)),
              std::make_pair(op::tryrel("a/."), answer::text("a")),
              std::make_pair(op::tryappend("a/b/c", "x"), answer::did(false)),
              std::make_pair(op::makefolder("b/a"), answer::did(true)),
              std::make_pair(op::append_("a//b", "x"), answer::did(false)),
              std::make_pair(op::write_("a/../b", "x"), answer::did(false)),
              std::make_pair(op::copy_("../a", "a/b"), answer::did(false)),
              std::make_pair(op::new_("..."), answer::did(true)),
              std::make_pair(op::new_("a/."), answer::did(false)),
              std::make_pair(op::tryread("../home/a/b"), answer::nothing()),
              std::make_pair(op::trywrite("../a", ""), answer::did(true)),
              std::make_pair(op::makefolder("b/c"), answer::did(true)),
              std::make_pair(op::tryremove("c"), answer::did(false)),
              std::make_pair(op::entries("a/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("a"), answer::did(true)),
              std::make_pair(op::makefolder("a/../a/b"), answer::did(true)),
              std::make_pair(op::entries("c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::abs("../home"),
                             answer::text("@/home/../home")),
              std::make_pair(op::makefolder("c"), answer::did(true)),
              std::make_pair(op::rename_("a", "a/../a/b"),
                             answer::did(false))}),
          List<std::pair<op, answer>>::of({
              std::make_pair(op::tryabs("."), answer::text("@/home/.")),
              std::make_pair(op::isfile("../home/a"), answer::did(false)),
              std::make_pair(op::new_("a/b"), answer::did(false)),
              std::make_pair(op::write_("../home/a", "x"), answer::did(true)),
              std::make_pair(op::tryremove("../a"), answer::did(false)),
              std::make_pair(op::append_("a/.b", ""), answer::did(false)),
              std::make_pair(op::rename_("../home/a/b", "a/b/c"),
                             answer::did(false)),
              std::make_pair(op::makefolder("a/.b"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::makefolder("b"), answer::did(true)),
              std::make_pair(op::rename_("../b/c", "a"), answer::did(false)),
              std::make_pair(op::exists_("a/c"), answer::did(false)),
              std::make_pair(op::tryread("a/b/../c"), answer::nothing()),
              std::make_pair(op::tryappend("c/../c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::open_("a/b/.."), answer::did(false)),
              std::make_pair(op::size("../a"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::read_("../home"), answer::did(false)),
              std::make_pair(op::exists_("a/c"), answer::did(false)),
              std::make_pair(op::tryremove("a"), answer::did(true)),
              std::make_pair(op::tryentries(""), answer::nothing()),
              std::make_pair(op::makefolder(""), answer::did(false)),
              std::make_pair(op::rename_("a", "a//b"), answer::did(false)),
              std::make_pair(op::size("..."),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::tryread("..."), answer::nothing()),
              std::make_pair(op::isfolder("../home"), answer::did(true)),
              std::make_pair(op::entries("a/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("."), answer::did(true)),
              std::make_pair(op::trywrite("b/c", ""), answer::did(true)),
              std::make_pair(op::isfile("a/b/.."), answer::did(false)),
              std::make_pair(
                  op::size("b/c"),
                  answer::number(std::make_optional<int64_t>(INT64_C(0)))),
              std::make_pair(op::abs("c"), answer::text("@/home/c")),
              std::make_pair(op::rel("../home/a"), answer::text("a")),
              std::make_pair(op::isfile("b/c"), answer::did(true)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::rename_("b/c", "a/.b"), answer::did(false)),
              std::make_pair(op::tryremove("c/../c"), answer::did(false)),
              std::make_pair(op::copy_("a/b/..", "b/a"), answer::did(false)),
              std::make_pair(op::isfile("a/b/.."), answer::did(false)),
              std::make_pair(op::makefolder("../home"), answer::did(true)),
              std::make_pair(op::size("a/../a/b"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::append_("b/a", ""), answer::did(true)),
              std::make_pair(op::makefolder("b/a"), answer::did(false)),
              std::make_pair(op::tryentries("../home"),
                             answer::names(List<std::string>::cons(
                                 "b", List<std::string>::nil()))),
              std::make_pair(op::size("a"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::open_("b/a"), answer::did(true)),
              std::make_pair(op::remove_("../b/c"), answer::did(false)),
              std::make_pair(op::makefolder("b/c"), answer::did(false)),
              std::make_pair(op::tryread("a"), answer::nothing()),
              std::make_pair(op::rename_("c/../c", "c"), answer::did(false)),
              std::make_pair(op::open_("a//b"), answer::did(false)),
              std::make_pair(op::write_("a/.", ""), answer::did(false)),
              std::make_pair(op::canon("a/b"), answer::text("")),
              std::make_pair(op::trycanon("c"), answer::nothing()),
              std::make_pair(op::rename_("a/c", "a//b"), answer::did(false)),
              std::make_pair(op::exists_(".."), answer::did(true)),
              std::make_pair(op::entries("a/b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryappend("a/../a/b", ""), answer::did(false)),
              std::make_pair(op::new_("../b/c"), answer::did(false)),
              std::make_pair(op::entries("a/../a/b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryremove("a/b/c"), answer::did(false)),
              std::make_pair(op::tryabs("a/c"), answer::text("@/home/a/c")),
              std::make_pair(op::tryappend("a/../a/b", "x"),
                             answer::did(false)),
              std::make_pair(op::entries("c/../c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("./a"), answer::did(true)),
              std::make_pair(op::entries("a"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::canon("a"), answer::text("@/home/a")),
              std::make_pair(op::write_("a/.b", ""), answer::did(true)),
              std::make_pair(op::rename_("a/b/c", "a"), answer::did(false)),
              std::make_pair(op::makefolder("../home/a"), answer::did(true)),
              std::make_pair(op::canon("c"), answer::text("")), std::make_pair(
                                                                    op::tryentries(
                                                                        "a/../b"),
                                                                    answer::names(List<std::string>::cons("a", List<std::string>::cons("c", List<std::string>::nil())))),
              std::make_pair(op::write_("../b/c", "x"), answer::did(false)),
              std::make_pair(op::makefolder("../home/a/b"), answer::did(true)),
              std::make_pair(op::makefolder("b/c"), answer::did(false)),
              std::make_pair(op::isfile("a/b"), answer::did(false)),
              std::make_pair(op::makefolder("../home/a/b"), answer::did(true)),
              std::make_pair(op::tryrel("b/c"), answer::text("b/c")),
              std::make_pair(op::rel("b/c"), answer::text("b/c")),
              std::make_pair(op::entries("a"),
                             answer::names(List<std::string>::cons(
                                 ".b", List<std::string>::cons(
                                           "b", List<std::string>::nil())))),
              std::make_pair(op::rename_("a/b/../c", "./a"),
                             answer::did(false)),
              std::make_pair(op::remove_("../b/c"), answer::did(false)),
              std::make_pair(op::trywrite("a/../a/b", ""), answer::did(false)),
              std::make_pair(op::rename_("../b/c", "a/c"), answer::did(false)),
              std::make_pair(op::trywrite("a/../b", ""), answer::did(false)),
              std::make_pair(op::open_("c"), answer::did(true)),
              std::make_pair(op::makefolder("..."), answer::did(true)),
              std::make_pair(op::canon("a/c"), answer::text("")),
              std::make_pair(op::trywrite("a/b/../c", "x"), answer::did(true)),
              std::make_pair(op::open_("a/b"), answer::did(false)),
              std::make_pair(op::rel("b/a"), answer::text("b/a")),
              std::make_pair(op::isfolder(".."), answer::did(true)),
              std::make_pair(op::write_("a/b", ""), answer::did(false)),
              std::make_pair(op::tryread("c/../c"), answer::nothing()),
              std::make_pair(op::removefolder("b/a"), answer::did(true)),
              std::make_pair(op::trywrite("a/../a/b", "x"), answer::did(false)),
              std::make_pair(op::makefolder("a"), answer::did(true)),
              std::make_pair(op::rename_("a//b", "a/b"), answer::did(true)),
              std::make_pair(op::rel("b/a"), answer::text("b/a")),
              std::make_pair(op::write_("a//b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryappend("a/b/c", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::new_("a/b"), answer::did(false)),
              std::make_pair(op::tryread("."), answer::nothing()),
              std::make_pair(op::tryappend("c/../c", ""), answer::did(false)),
              std::make_pair(op::write_("a//b", ""), answer::did(false)),
              std::make_pair(op::makefolder("a//b"), answer::did(true)),
              std::make_pair(
                  op::size("a/c"),
                  answer::number(std::make_optional<int64_t>(INT64_C(1)))),
              std::make_pair(op::tryappend("a/b/c", "x"), answer::did(true)),
              std::make_pair(op::makefolder("..."), answer::did(true)),
              std::make_pair(op::tryabs("a/b"), answer::text("@/home/a/b")),
              std::make_pair(op::entries("b"),
                             answer::names(List<std::string>::cons(
                                 "c", List<std::string>::nil()))),
              std::make_pair(op::exists_("../home"), answer::did(true)),
              std::make_pair(op::write_("a/../a/b", ""), answer::did(false)),
              std::make_pair(
                  op::size("a/c"),
                  answer::number(std::make_optional<int64_t>(INT64_C(1)))),
              std::make_pair(op::makefolder("."), answer::did(true)),
              std::make_pair(op::isfolder("../home/a"), answer::did(true)),
              std::make_pair(op::rename_("a", "a/b/../c"), answer::did(false)),
              std::make_pair(
                  op::entries("./"),
                  answer::names(List<std::string>::of({"...", "a", "b", "c"}))),
              std::make_pair(op::read_("c"), answer::text("")),
              std::make_pair(op::exists_("c"), answer::did(true)),
              std::make_pair(op::rename_("c", "./a"), answer::did(false)),
              std::make_pair(op::tryentries("b"),
                             answer::names(List<std::string>::cons(
                                 "c", List<std::string>::nil()))),
              std::make_pair(op::trywrite("a/../b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryread("c"), answer::text("")),
              std::make_pair(op::rel("./a"), answer::text("a")),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::canon(".."), answer::text("@")),
              std::make_pair(op::canon("a"), answer::text("@/home/a")),
              std::make_pair(op::isfolder("b"), answer::did(true)),
              std::make_pair(op::makefolder("a"), answer::did(true)),
              std::make_pair(op::abs("../home/a"),
                             answer::text("@/home/../home/a")),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryabs(".."), answer::text("@/home/..")),
              std::make_pair(op::entries("c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::canon("a/b"), answer::text("@/home/a/b")),
              std::make_pair(op::isfolder("a//b"), answer::did(true)),
              std::make_pair(op::makefolder("a/b/../c"), answer::did(false)),
              std::make_pair(op::new_("a/b/"), answer::did(false))}),
          List<std::pair<op, answer>>::of({
              std::make_pair(op::makefolder("b/c"), answer::did(true)),
              std::make_pair(op::read_("b/c"), answer::did(false)),
              std::make_pair(op::rename_("c/../c", "a"), answer::did(false)),
              std::make_pair(op::write_("a//b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::makefolder(".."), answer::did(true)),
              std::make_pair(op::exists_("a/"), answer::did(false)),
              std::make_pair(op::entries("a/b/.."),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::abs("b/c"), answer::text("@/home/b/c")),
              std::make_pair(op::tryentries("b/a"), answer::nothing()),
              std::make_pair(op::size("b/a"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::trycanon("../home/a"), answer::nothing()),
              std::make_pair(op::rename_("c", "../a"), answer::did(false)),
              std::make_pair(op::exists_("..."), answer::did(false)),
              std::make_pair(op::rename_("a/c", "a/b"), answer::did(false)),
              std::make_pair(op::tryentries("../home/a"), answer::nothing()),
              std::make_pair(op::open_("b/c"), answer::did(false)),
              std::make_pair(op::open_("a"), answer::did(true)), std::make_pair(
                                                                     op::tryappend(
                                                                         "b",
                                                                         "some bytes"),
                                                                     answer::did(
                                                                         false)),
              std::make_pair(op::rename_("a/b", "../b/c"), answer::did(false)),
              std::make_pair(op::makefolder("./"), answer::did(true)),
              std::make_pair(op::rename_("b/a", "a/b"), answer::did(false)),
              std::make_pair(op::isfolder(""), answer::did(false)),
              std::make_pair(op::write_("a/b/c", ""), answer::did(false)),
              std::make_pair(op::write_("a/b/..", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryappend("c", ""), answer::did(true)),
              std::make_pair(op::tryread(""), answer::nothing()),
              std::make_pair(op::rel("./a"), answer::text("a")),
              std::make_pair(op::exists_("a//b"), answer::did(false)),
              std::make_pair(op::write_("b", "some bytes"), answer::did(false)),
              std::make_pair(op::tryread("a/b"), answer::nothing()),
              std::make_pair(op::canon("b"), answer::text("@/home/b")),
              std::make_pair(op::tryread("b/a"), answer::nothing()),
              std::make_pair(op::isfolder("a/.b"), answer::did(false)),
              std::make_pair(op::new_("a/.b"), answer::did(false)),
              std::make_pair(op::tryread("a/b/.."), answer::nothing()),
              std::make_pair(op::tryappend("a/b/../c", "x"),
                             answer::did(false)),
              std::make_pair(op::canon(".."), answer::text("@")),
              std::make_pair(op::abs("c/../c"), answer::text("@/home/c/../c")),
              std::make_pair(op::makefolder("../a"), answer::did(true)),
              std::make_pair(op::makefolder("b"), answer::did(true)),
              std::make_pair(op::rename_("a//b", "a/c"), answer::did(false)),
              std::make_pair(op::tryrel("c"), answer::text("c")),
              std::make_pair(op::isfolder(""), answer::did(false)),
              std::make_pair(op::copy_("b", "./"), answer::did(false)),
              std::make_pair(op::size("a/."),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::trycanon("b"), answer::text("@/home/b")),
              std::make_pair(op::new_("c"), answer::did(false)),
              std::make_pair(op::makefolder("b/c"), answer::did(true)),
              std::make_pair(op::entries("a/"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("a/b/c"), answer::did(false)),
              std::make_pair(op::new_("a/b/"), answer::did(false)),
              std::make_pair(op::open_("a/b/c"), answer::did(false)),
              std::make_pair(op::copy_("c", "../b/c"), answer::did(false)),
              std::make_pair(op::tryabs("a/b"), answer::text("@/home/a/b")),
              std::make_pair(op::tryread("a//b"), answer::nothing()),
              std::make_pair(op::tryremove("c"), answer::did(true)),
              std::make_pair(op::makefolder("a/../b"), answer::did(false)),
              std::make_pair(op::tryread("b/a"), answer::nothing()),
              std::make_pair(op::exists_("c/../c"), answer::did(false)),
              std::make_pair(op::rename_("../b/c", "./a"), answer::did(false)),
              std::make_pair(op::entries("b"),
                             answer::names(List<std::string>::cons(
                                 "c", List<std::string>::nil()))),
              std::make_pair(op::canon("a/.b"), answer::text("")),
              std::make_pair(op::tryappend("a/b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryentries("../a"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryabs(".."), answer::text("@/home/..")),
              std::make_pair(op::write_("b/a", "some bytes"),
                             answer::did(true)),
              std::make_pair(
                  op::size("a"),
                  answer::number(std::make_optional<int64_t>(INT64_C(0)))),
              std::make_pair(op::tryappend("a/b/c", ""), answer::did(false)),
              std::make_pair(op::tryentries("b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::rename_("a/../a/b", "../b/c"),
                             answer::did(false)),
              std::make_pair(op::rename_("b/a", "a/b/../c"),
                             answer::did(false)),
              std::make_pair(op::canon("a"), answer::text("@/home/a")),
              std::make_pair(op::makefolder("a//b"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryappend("b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::makefolder("./a"), answer::did(false)),
              std::make_pair(op::abs("a/b/c"), answer::text("@/home/a/b/c")),
              std::make_pair(op::read_("../a"), answer::did(false)),
              std::make_pair(op::tryremove("a/.b"), answer::did(false)),
              std::make_pair(op::makefolder("../a"), answer::did(true)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryappend("...", "x"), answer::did(true)),
              std::make_pair(op::tryremove("a/b/c"), answer::did(false)),
              std::make_pair(op::canon("b/a"), answer::text("@/home/b/a")),
              std::make_pair(op::isfolder("../home/a"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryread("a/b"), answer::nothing()),
              std::make_pair(op::makefolder("../a"), answer::did(true)),
              std::make_pair(op::makefolder("a/b/../c"), answer::did(false)),
              std::make_pair(op::rename_("a//b", "c/../c"), answer::did(false)),
              std::make_pair(op::open_("b"), answer::did(false)),
              std::make_pair(op::trywrite("...", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::rename_("b", "b"), answer::did(true)),
              std::make_pair(op::abs("b/c"), answer::text("@/home/b/c")),
              std::make_pair(op::write_("b/c", ""), answer::did(false)),
              std::make_pair(op::tryread("../b/c"), answer::nothing()),
              std::make_pair(op::tryappend("b/c", ""), answer::did(false)),
              std::make_pair(op::copy_("a/c", "c/../c"), answer::did(false)),
              std::make_pair(op::new_("b/a"), answer::did(false)),
              std::make_pair(op::trywrite("a/b/", ""), answer::did(false)),
              std::make_pair(op::append_("a/.b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::write_("a//b", ""), answer::did(false)),
              std::make_pair(op::tryremove("a/c"), answer::did(false)),
              std::make_pair(op::append_("a//b", ""), answer::did(false)),
              std::make_pair(op::isfolder("a/."), answer::did(false)),
              std::make_pair(op::tryread("a/b/"), answer::nothing()),
              std::make_pair(op::rename_("b", "a//b"), answer::did(false)),
              std::make_pair(op::makefolder("a/b"), answer::did(false)),
              std::make_pair(op::write_("../home/a", ""), answer::did(true)),
              std::make_pair(op::entries("a/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::trywrite("../b/", "x"), answer::did(false)),
              std::make_pair(op::canon("../a"), answer::text("@/a")),
              std::make_pair(op::canon("a/c"), answer::text("")),
              std::make_pair(op::tryappend("a/b", "x"), answer::did(false)),
              std::make_pair(op::tryremove("b"), answer::did(false)),
              std::make_pair(op::rename_("a/b", "../home/a"),
                             answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryread("a/../a/b"), answer::nothing()),
              std::make_pair(op::makefolder("a/b/../c"), answer::did(false)),
              std::make_pair(op::tryentries("a/b"), answer::nothing()),
              std::make_pair(op::rel("./"), answer::text(".")),
              std::make_pair(op::write_("../b/c", "x"), answer::did(false)),
              std::make_pair(op::write_("a/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::trywrite("a//b", "x"), answer::did(false)),
              std::make_pair(op::trywrite("..", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::open_("a/./b"), answer::did(false)),
              std::make_pair(op::new_("../a"), answer::did(false)),
              std::make_pair(op::rename_("b", "./a"), answer::did(false)),
              std::make_pair(op::rel("c"), answer::text("c")),
              std::make_pair(op::rename_("b/c", "a/b/c"), answer::did(false)),
              std::make_pair(op::entries("a/"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryentries("a/b/c"), answer::nothing()),
              std::make_pair(op::rel("b/a"), answer::text("b/a")),
              std::make_pair(op::isfolder("a"), answer::did(false)),
              std::make_pair(op::tryappend("a/b/", "x"), answer::did(false)),
              std::make_pair(op::exists_("../home/a"), answer::did(true))}),
          List<std::pair<op, answer>>::of({
              std::make_pair(op::write_("c", "x"), answer::did(true)),
              std::make_pair(op::rel("c"), answer::text("c")),
              std::make_pair(op::open_("a/."), answer::did(false)),
              std::make_pair(op::tryread("a//b"), answer::nothing()),
              std::make_pair(op::entries("b/a"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::new_("b"), answer::did(true)), std::make_pair(
                                                                    op::write_(
                                                                        "a/b",
                                                                        "some bytes"),
                                                                    answer::did(
                                                                        false)),
              std::make_pair(op::canon("b"), answer::text("@/home/b")),
              std::make_pair(op::write_("a/b", "x"), answer::did(false)),
              std::make_pair(op::size("../home/a"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::makefolder("a/.b"), answer::did(true)),
              std::make_pair(op::write_("...", "x"), answer::did(true)),
              std::make_pair(op::tryappend(".", "x"), answer::did(false)),
              std::make_pair(op::entries("b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("b/a"), answer::did(false)),
              std::make_pair(op::tryabs("a/c"), answer::text("@/home/a/c")),
              std::make_pair(op::makefolder("b"), answer::did(false)),
              std::make_pair(op::makefolder("../b/c"), answer::did(true)),
              std::make_pair(op::exists_("a/."), answer::did(true)),
              std::make_pair(op::tryabs("a/b/c"), answer::text("@/home/a/b/c")),
              std::make_pair(op::makefolder("b/c"), answer::did(false)),
              std::make_pair(op::read_("a/.b"), answer::did(false)),
              std::make_pair(op::exists_("a/.b"), answer::did(true)),
              std::make_pair(op::isfile("c/../c"), answer::did(false)),
              std::make_pair(op::new_("b/c"), answer::did(false)),
              std::make_pair(op::rename_("a/b/c", "a/b"), answer::did(false)),
              std::make_pair(op::tryentries("../b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryread("c"), answer::text("x")),
              std::make_pair(op::tryappend("a", ""), answer::did(false)),
              std::make_pair(op::trywrite("../home/a", "x"),
                             answer::did(false)),
              std::make_pair(op::open_("a//b"), answer::did(true)),
              std::make_pair(op::write_("./", ""), answer::did(false)),
              std::make_pair(op::trywrite("b/c", ""), answer::did(false)),
              std::make_pair(op::tryremove("a"), answer::did(false)),
              std::make_pair(op::makefolder("c/../c"), answer::did(false)),
              std::make_pair(op::tryread("."), answer::nothing()),
              std::make_pair(op::tryappend("../a", "x"), answer::did(true)),
              std::make_pair(op::isfolder("a/"), answer::did(true)),
              std::make_pair(op::exists_("c/../c"), answer::did(false)),
              std::make_pair(op::trywrite("", ""), answer::did(false)),
              std::make_pair(op::abs("b"), answer::text("@/home/b")),
              std::make_pair(op::tryentries("c"), answer::nothing()),
              std::make_pair(op::rename_("../home/a", "b/c"),
                             answer::did(false)),
              std::make_pair(op::makefolder("a/b/c"), answer::did(false)),
              std::make_pair(op::size("a"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::read_("a"), answer::did(false)),
              std::make_pair(op::rel("a/./b"), answer::text("a/b")),
              std::make_pair(op::tryread("c"), answer::text("x")),
              std::make_pair(op::read_("c"), answer::text("x")),
              std::make_pair(op::tryappend("a/", ""), answer::did(false)),
              std::make_pair(op::copy_("a/c", "a/.b"), answer::did(false)),
              std::make_pair(op::makefolder("."), answer::did(true)),
              std::make_pair(op::tryrel("../b/"), answer::text("../b")),
              std::make_pair(op::tryrel("a/b"), answer::text("a/b")),
              std::make_pair(op::rel("..."), answer::text("...")),
              std::make_pair(op::tryrel("c"), answer::text("c")),
              std::make_pair(op::rel("b"), answer::text("b")),
              std::make_pair(op::makefolder("a/b/c"), answer::did(false)),
              std::make_pair(op::new_("a//b"), answer::did(false)),
              std::make_pair(op::rename_("../home/a/b", "c"),
                             answer::did(true)),
              std::make_pair(op::tryappend("b/c", ""), answer::did(false)),
              std::make_pair(op::trywrite("../a", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::makefolder("a/.b"), answer::did(true)),
              std::make_pair(op::write_("b/a", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::remove_("c"), answer::did(false)),
              std::make_pair(op::write_("b", "some bytes"), answer::did(true)),
              std::make_pair(op::entries(""),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder(".."), answer::did(true)),
              std::make_pair(op::canon("./"), answer::text("@/home")),
              std::make_pair(op::rename_("../b/c", "c"), answer::did(true)),
              std::make_pair(op::tryentries("b/c"), answer::nothing()),
              std::make_pair(op::tryappend("a/", ""), answer::did(false)),
              std::make_pair(op::makefolder("b/c"), answer::did(false)),
              std::make_pair(op::tryread("../home"), answer::nothing()),
              std::make_pair(op::tryappend("a/./b", "x"), answer::did(true)),
              std::make_pair(op::removefolder("../a"), answer::did(true)),
              std::make_pair(op::canon("a/./b"), answer::text("@/home/a/b")),
              std::make_pair(op::trycanon("a/b/c"), answer::nothing()),
              std::make_pair(op::copy_("c", "a//b"), answer::did(false)),
              std::make_pair(op::makefolder("../home/a"), answer::did(true)),
              std::make_pair(op::canon(".."), answer::text("@")),
              std::make_pair(op::abs("b"), answer::text("@/home/b")),
              std::make_pair(op::append_("../a", "x"), answer::did(true)),
              std::make_pair(op::tryrel("./a"), answer::text("a")),
              std::make_pair(op::removefolder("./a"), answer::did(true)),
              std::make_pair(op::rename_("a/b", "b"), answer::did(false)),
              std::make_pair(op::read_("a/b/../c"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::isfile("b"), answer::did(true)),
              std::make_pair(op::canon("./"), answer::text("@/home")),
              std::make_pair(op::tryappend("a/b/c", ""), answer::did(false)),
              std::make_pair(op::copy_("../a", "./"), answer::did(false)),
              std::make_pair(
                  op::entries("../home"),
                  answer::names(List<std::string>::of({"...", "b", "c"}))),
              std::make_pair(op::tryread("a/b/c"), answer::nothing()),
              std::make_pair(op::canon("./a"), answer::text("")),
              std::make_pair(op::tryread("b"), answer::text("some bytes")),
              std::make_pair(op::tryremove("c/../c"), answer::did(true)),
              std::make_pair(op::trycanon("b/c"), answer::nothing()),
              std::make_pair(op::tryread("./"), answer::nothing()),
              std::make_pair(op::abs("a/c"), answer::text("@/home/a/c")),
              std::make_pair(op::write_("a/b/c", "x"), answer::did(false)),
              std::make_pair(op::read_("a/c"), answer::did(false)),
              std::make_pair(op::makefolder("../home/a"), answer::did(true)),
              std::make_pair(op::makefolder("../b/c"), answer::did(true)),
              std::make_pair(op::entries("a/b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryremove("a/c"), answer::did(false)),
              std::make_pair(op::rel("./a"), answer::text("a")),
              std::make_pair(op::rename_("a/c", "b/c"), answer::did(false)),
              std::make_pair(op::removefolder("a/../b"), answer::did(true)),
              std::make_pair(op::rename_("./a", "../home/a"),
                             answer::did(true)),
              std::make_pair(op::write_("c/../c", ""), answer::did(false)),
              std::make_pair(op::write_("../a", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::tryread("a/b/"), answer::nothing()),
              std::make_pair(op::rel("..."), answer::text("...")),
              std::make_pair(op::tryread("a/b/"), answer::nothing()),
              std::make_pair(op::tryremove("a/c"), answer::did(false)),
              std::make_pair(op::tryread("..."), answer::text("x")),
              std::make_pair(op::rename_("a/b", "a/b/../c"),
                             answer::did(false)),
              std::make_pair(op::canon("a/b"), answer::text("")),
              std::make_pair(op::tryappend("a/.", "x"), answer::did(false)),
              std::make_pair(op::trywrite("../home", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::rename_("../home/a", "../a"),
                             answer::did(false)),
              std::make_pair(op::rename_("c", "b/c"), answer::did(false)),
              std::make_pair(op::makefolder("a/./b"), answer::did(true)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::write_("b/c", ""), answer::did(false)),
              std::make_pair(op::copy_("b/a", ""), answer::did(false)),
              std::make_pair(op::tryread("a/b/../c"), answer::nothing()),
              std::make_pair(op::tryappend("...", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::rename_("../b/c", "a/b/c"), answer::did(true)),
              std::make_pair(op::abs("a/.b"), answer::text("@/home/a/.b")),
              std::make_pair(op::rename_("...", "c"), answer::did(true)),
              std::make_pair(op::tryappend("a", ""), answer::did(false)),
              std::make_pair(op::tryread("a/b/"), answer::nothing()),
              std::make_pair(op::isfolder("a/../a/b"), answer::did(true)),
              std::make_pair(op::entries("a/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::append_("a", "x"), answer::did(false)),
              std::make_pair(op::open_("a"), answer::did(false)),
              std::make_pair(op::canon("a/../a/b"), answer::text("@/home/a/b")),
              std::make_pair(op::tryabs("a/b"), answer::text("@/home/a/b")),
              std::make_pair(op::makefolder("a"), answer::did(true)),
              std::make_pair(op::rename_("a/b", "../b/c"), answer::did(true))}),
          List<std::pair<op, answer>>::of({
              std::make_pair(op::trycanon("../a"), answer::nothing()),
              std::make_pair(op::tryremove("../b/c"), answer::did(false)),
              std::make_pair(op::makefolder("c"), answer::did(true)),
              std::make_pair(op::size("b/c"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::entries("../b/"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::entries("c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::rename_("...", "../home/a"),
                             answer::did(false)),
              std::make_pair(op::remove_("c"), answer::did(false)),
              std::make_pair(op::abs("b/c"), answer::text("@/home/b/c")),
              std::make_pair(op::size("../home/a"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::read_("a/b/c"), answer::did(false)),
              std::make_pair(op::entries("a/.b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::size("a/"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::tryread("a/b"), answer::nothing()),
              std::make_pair(op::size("a/.b"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::new_("../home/a"), answer::did(true)),
              std::make_pair(op::trywrite("c", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::tryread("a//b"), answer::nothing()),
              std::make_pair(op::rename_("a/c", "b/a"), answer::did(false)),
              std::make_pair(op::write_("../b/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::append_("../b/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryappend("c/../c", ""), answer::did(false)),
              std::make_pair(op::canon("a/b"), answer::text("")),
              std::make_pair(op::remove_("b/a"), answer::did(false)),
              std::make_pair(op::tryentries("a/b/c"), answer::nothing()),
              std::make_pair(op::makefolder("b"), answer::did(true)),
              std::make_pair(op::entries("a/./b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryappend("../home", "x"), answer::did(false)),
              std::make_pair(op::isfolder("../b/"), answer::did(false)),
              std::make_pair(op::isfile("a//b"), answer::did(false)),
              std::make_pair(op::abs("../home/a"),
                             answer::text("@/home/../home/a")),
              std::make_pair(op::tryentries(""), answer::nothing()),
              std::make_pair(op::write_("a//b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::rename_("../home/a/b", "a/.b"),
                             answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::entries("c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder(""), answer::did(false)),
              std::make_pair(op::write_("a/./b", "x"), answer::did(false)),
              std::make_pair(op::rel("../a"), answer::text("../a")),
              std::make_pair(op::makefolder("a//b"), answer::did(false)),
              std::make_pair(op::size("a/"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::tryread("a/./b"), answer::nothing()),
              std::make_pair(op::tryappend("../b/", ""), answer::did(false)),
              std::make_pair(op::trywrite("c", ""), answer::did(true)),
              std::make_pair(op::tryread(".."), answer::nothing()),
              std::make_pair(op::entries("a/b/.."),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::entries("a"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("c"), answer::did(false)),
              std::make_pair(op::exists_("b/a"), answer::did(false)),
              std::make_pair(op::new_("b/c"), answer::did(true)),
              std::make_pair(op::isfile("../b/c"), answer::did(false)),
              std::make_pair(op::tryappend("a", ""), answer::did(true)),
              std::make_pair(op::tryentries("a/."), answer::nothing()),
              std::make_pair(op::size("a/b/c"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::rename_("b/a", "a/b"), answer::did(false)),
              std::make_pair(op::tryread("c/../c"), answer::nothing()),
              std::make_pair(op::tryread("a/"), answer::nothing()),
              std::make_pair(op::trywrite("a/b/../c", "x"), answer::did(false)),
              std::make_pair(op::rename_("b/a", "c"), answer::did(false)),
              std::make_pair(op::rename_("../home/a/b", "a/b"),
                             answer::did(false)),
              std::make_pair(op::tryread("../home"), answer::nothing()),
              std::make_pair(op::exists_("."), answer::did(true)),
              std::make_pair(op::write_("../home/a/b", "x"),
                             answer::did(false)),
              std::make_pair(op::rel("b/c"), answer::text("b/c")),
              std::make_pair(op::makefolder("c/../c"), answer::did(false)),
              std::make_pair(op::trywrite("a/.b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::makefolder("b/c"), answer::did(false)),
              std::make_pair(op::tryread("c/../c"), answer::nothing()),
              std::make_pair(op::exists_("a/b/c"), answer::did(false)),
              std::make_pair(op::remove_("../home/a"), answer::did(false)),
              std::make_pair(op::trywrite("../b/", "x"), answer::did(false)),
              std::make_pair(op::tryread("a/b"), answer::nothing()),
              std::make_pair(op::tryremove("a"), answer::did(false)),
              std::make_pair(op::tryread("../home"), answer::nothing()),
              std::make_pair(op::rename_("a/c", "a/../a/b"),
                             answer::did(false)),
              std::make_pair(op::entries("a"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::append_("a/.", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryabs("b"), answer::text("@/home/b")),
              std::make_pair(op::size("."),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryentries(".."),
                             answer::names(List<std::string>::cons(
                                 "home", List<std::string>::nil()))),
              std::make_pair(op::trywrite("../home", "x"), answer::did(false)),
              std::make_pair(op::tryremove("a"), answer::did(false)),
              std::make_pair(op::new_("b/c"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryread("a"), answer::nothing()),
              std::make_pair(op::tryappend("b/a", ""), answer::did(true)),
              std::make_pair(op::makefolder("a/b"), answer::did(true)),
              std::make_pair(op::remove_("b/a"), answer::did(false)),
              std::make_pair(op::isfolder("b/c"), answer::did(false)),
              std::make_pair(op::isfolder("a"), answer::did(true)),
              std::make_pair(op::open_(""), answer::did(false)),
              std::make_pair(op::tryremove("a/b/c"), answer::did(false)),
              std::make_pair(op::exists_("a/b/c"), answer::did(false)),
              std::make_pair(op::makefolder("a/c"), answer::did(true)),
              std::make_pair(op::tryread("../home/a"), answer::nothing()),
              std::make_pair(op::makefolder("a/b/.."), answer::did(true)),
              std::make_pair(op::tryread("a"), answer::nothing()),
              std::make_pair(op::canon("./a"), answer::text("@/home/a")),
              std::make_pair(op::remove_("a/b/c"), answer::did(false)),
              std::make_pair(op::makefolder(".."), answer::did(true)),
              std::make_pair(op::entries("a/.b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::write_("a/./b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryread("a/."), answer::nothing()),
              std::make_pair(op::makefolder("a/b/.."), answer::did(true)),
              std::make_pair(op::entries("a"),
                             answer::names(List<std::string>::cons(
                                 "b", List<std::string>::cons(
                                          "c", List<std::string>::nil())))),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryentries("../b/c"), answer::nothing()),
              std::make_pair(op::trywrite("b/a", ""), answer::did(true)),
              std::make_pair(op::trycanon("./a"), answer::text("@/home/a")),
              std::make_pair(op::write_("a/./b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::read_("a/b/../c"), answer::did(false)),
              std::make_pair(op::rel("a/./b"), answer::text("a/b")),
              std::make_pair(op::trycanon("../home/a/b"),
                             answer::text("@/home/a/b")),
              std::make_pair(op::rename_("...", "../home/a/b"),
                             answer::did(false)),
              std::make_pair(op::tryentries("a/../b"),
                             answer::names(List<std::string>::cons(
                                 "a", List<std::string>::cons(
                                          "c", List<std::string>::nil())))),
              std::make_pair(op::rename_("c/../c", "a/.b"), answer::did(false)),
              std::make_pair(op::makefolder("./a"), answer::did(true)),
              std::make_pair(op::isfolder("../home/a/b"), answer::did(true)),
              std::make_pair(op::isfile("b"), answer::did(false)),
              std::make_pair(op::append_("../b/c", "x"), answer::did(false)),
              std::make_pair(op::open_("../home"), answer::did(false)),
              std::make_pair(op::canon("a/c"), answer::text("@/home/a/c")),
              std::make_pair(op::canon("a/c"), answer::text("@/home/a/c")),
              std::make_pair(op::read_("a/b/../c"), answer::did(false)),
              std::make_pair(op::rename_("a/b/c", "a/b/../c"),
                             answer::did(false)),
              std::make_pair(op::copy_("a/b/c", "b/c"), answer::did(false)),
              std::make_pair(op::removefolder("b/c"), answer::did(true)),
              std::make_pair(op::makefolder("a//b"), answer::did(true)),
              std::make_pair(op::write_("b", ""), answer::did(false)),
              std::make_pair(op::write_("c", "some bytes"), answer::did(true)),
              std::make_pair(op::read_("b/a"), answer::text("")),
              std::make_pair(op::makefolder("..."), answer::did(true)),
              std::make_pair(op::rel("a/c"), answer::text("a/c")),
              std::make_pair(op::tryread("c"), answer::text("some bytes")),
              std::make_pair(op::open_("../a"), answer::did(true)),
              std::make_pair(op::tryentries("c"), answer::nothing()),
              std::make_pair(op::read_("b/c"), answer::did(false)),
              std::make_pair(op::removefolder("a/.b"), answer::did(true)),
              std::make_pair(op::remove_("c"), answer::did(false)),
              std::make_pair(op::tryremove("a/b"), answer::did(true))}),
          List<std::pair<op, answer>>::of({
              std::make_pair(op::open_("../home/a/b"), answer::did(false)),
              std::make_pair(op::tryrel("..."), answer::text("...")),
              std::make_pair(op::entries("a/b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("./a"), answer::did(true)),
              std::make_pair(op::tryread("a/b/c"), answer::nothing()),
              std::make_pair(op::exists_("b/c"), answer::did(false)),
              std::make_pair(op::isfolder("a/b"), answer::did(false)),
              std::make_pair(op::exists_("a//b"), answer::did(false)),
              std::make_pair(op::write_("../home/a", ""), answer::did(false)),
              std::make_pair(op::makefolder("a"), answer::did(true)),
              std::make_pair(op::read_("./"), answer::did(false)),
              std::make_pair(op::rename_("b/c", "../a"), answer::did(false)),
              std::make_pair(op::isfile("../b/"), answer::did(false)),
              std::make_pair(op::exists_("../b/c"), answer::did(false)),
              std::make_pair(op::append_("b/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::trywrite("a/c", ""), answer::did(true)),
              std::make_pair(op::rename_("b/a", "b/a"), answer::did(false)),
              std::make_pair(op::trywrite("", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::canon("a"), answer::text("@/home/a")),
              std::make_pair(op::tryremove("a/../a/b"), answer::did(false)),
              std::make_pair(op::tryremove("a/b/../c"), answer::did(false)),
              std::make_pair(op::tryappend("a/.", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::exists_(".."), answer::did(true)),
              std::make_pair(op::isfile("..."), answer::did(false)),
              std::make_pair(op::tryappend("c", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::makefolder("a/b/c"), answer::did(true)),
              std::make_pair(op::tryread("../b/"), answer::nothing()),
              std::make_pair(op::canon("a/b/.."), answer::text("@/home/a")),
              std::make_pair(op::tryread("a/b"), answer::nothing()),
              std::make_pair(op::entries("..."),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryread("."), answer::nothing()),
              std::make_pair(op::rel("a/./b"), answer::text("a/b")),
              std::make_pair(op::tryread("a/b/../c"), answer::text("")),
              std::make_pair(op::tryrel("a/../a/b"), answer::text("a/b")),
              std::make_pair(op::rename_("a/b", "a/../b"), answer::did(true)),
              std::make_pair(op::tryappend("a/b/c", "x"), answer::did(false)),
              std::make_pair(op::copy_("c", "."), answer::did(false)),
              std::make_pair(op::tryentries("b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryabs("a/b"), answer::text("@/home/a/b")),
              std::make_pair(op::write_("a/b/", ""), answer::did(false)),
              std::make_pair(op::makefolder("a/b/c"), answer::did(true)),
              std::make_pair(op::tryread("a/b"), answer::nothing()),
              std::make_pair(op::entries("../b/"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::new_("a/c"), answer::did(false)),
              std::make_pair(op::copy_("a/", "a/../a/b"), answer::did(false)),
              std::make_pair(op::tryabs("b/a"), answer::text("@/home/b/a")),
              std::make_pair(op::rename_("a/b/c", "b/c"), answer::did(true)),
              std::make_pair(op::rel("./a"), answer::text("a")),
              std::make_pair(op::rename_("../a", "c/../c"), answer::did(false)),
              std::make_pair(op::tryread("a/b/c"), answer::nothing()),
              std::make_pair(op::tryappend("a//b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::entries("a/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryremove("a/../a/b"), answer::did(true)),
              std::make_pair(op::trycanon("a/"), answer::text("@/home/a")),
              std::make_pair(op::size("."),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::copy_("a/../a/b", "a/../b"),
                             answer::did(false)),
              std::make_pair(op::tryread("a/../b"), answer::nothing()),
              std::make_pair(op::trywrite("a/", ""), answer::did(false)),
              std::make_pair(op::append_("../b/", ""), answer::did(false)),
              std::make_pair(op::isfile("a/b"), answer::did(false)),
              std::make_pair(op::rename_("b/c", "b/a"), answer::did(true)),
              std::make_pair(op::tryread("a/."), answer::nothing()),
              std::make_pair(op::open_("a/./b"), answer::did(true)),
              std::make_pair(op::read_("a/b/"), answer::did(false)),
              std::make_pair(op::entries("b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryentries(""), answer::nothing()),
              std::make_pair(op::tryappend("b/c", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::rename_("c", "a/b/c"), answer::did(false)),
              std::make_pair(op::trywrite("./a", "x"), answer::did(false)),
              std::make_pair(op::makefolder("c"), answer::did(false)),
              std::make_pair(op::trywrite("a/.", "x"), answer::did(false)),
              std::make_pair(op::size("a/b/.."),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::exists_("b"), answer::did(true)),
              std::make_pair(op::tryappend("b/a", "x"), answer::did(false)),
              std::make_pair(op::tryread("./"), answer::nothing()),
              std::make_pair(op::copy_("...", "../a"), answer::did(false)),
              std::make_pair(op::tryabs("c"), answer::text("@/home/c")),
              std::make_pair(op::append_("a/.", ""), answer::did(false)),
              std::make_pair(op::makefolder("a/../a/b"), answer::did(false)),
              std::make_pair(op::tryread("a/c"), answer::text("")),
              std::make_pair(op::new_("c"), answer::did(false)), std::make_pair(
                                                                     op::append_(
                                                                         "c/../c",
                                                                         "some bytes"),
                                                                     answer::did(
                                                                         false)),
              std::make_pair(op::write_("../b/", ""), answer::did(false)),
              std::make_pair(op::tryread("a"), answer::nothing()),
              std::make_pair(op::trycanon("b"), answer::text("@/home/b")),
              std::make_pair(op::open_("a"), answer::did(false)),
              std::make_pair(op::rename_("a/b", "./a"), answer::did(false)),
              std::make_pair(op::open_("../b/c"), answer::did(false)),
              std::make_pair(op::new_("a//b"), answer::did(false)),
              std::make_pair(op::tryappend("b", ""), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::makefolder("b/c"), answer::did(false)),
              std::make_pair(op::tryappend("c", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::open_("../home/a/b"), answer::did(true)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::new_("a/./b"), answer::did(false)),
              std::make_pair(op::makefolder("a/b/../c"), answer::did(false)),
              std::make_pair(op::isfolder("a/."), answer::did(true)),
              std::make_pair(op::tryremove("a//b"), answer::did(true)),
              std::make_pair(op::canon("a/../a/b"), answer::text("")),
              std::make_pair(op::removefolder("a//b"), answer::did(true)),
              std::make_pair(op::copy_("a", "./"), answer::did(false)),
              std::make_pair(op::tryread("a/b"), answer::nothing()),
              std::make_pair(op::open_("a/./b"), answer::did(true)),
              std::make_pair(op::tryread("a/../a/b"), answer::text("")),
              std::make_pair(op::rel("b/a"), answer::text("b/a")),
              std::make_pair(op::tryappend("a", ""), answer::did(false)),
              std::make_pair(op::write_("a", ""), answer::did(false)),
              std::make_pair(op::tryread("../home"), answer::nothing()),
              std::make_pair(op::canon("a/."), answer::text("@/home/a")),
              std::make_pair(op::makefolder("a/b"), answer::did(false)),
              std::make_pair(op::makefolder("b/c"), answer::did(false)),
              std::make_pair(op::write_("./", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::open_("a/"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::trywrite("a", "x"), answer::did(false)),
              std::make_pair(op::tryremove("a/b"), answer::did(true)),
              std::make_pair(op::trywrite("a/", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::write_("a/b/c", ""), answer::did(false)),
              std::make_pair(op::append_("a", ""), answer::did(false)),
              std::make_pair(op::trywrite("b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::entries("../b/"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::rename_("../b/c", "..."), answer::did(false)),
              std::make_pair(op::canon("a/b"), answer::text("")),
              std::make_pair(op::write_("a/c", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::trycanon("a//b"), answer::nothing()),
              std::make_pair(op::tryread("a/b"), answer::nothing()),
              std::make_pair(op::isfile("../home/a/b"), answer::did(false)),
              std::make_pair(op::rel("b/a"), answer::text("b/a")),
              std::make_pair(op::trywrite("./", "x"), answer::did(false)),
              std::make_pair(op::remove_("a/b/c"), answer::did(false)),
              std::make_pair(op::tryappend("a/b/..", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryabs("..."), answer::text("@/home/...")),
              std::make_pair(op::tryrel("b/a"), answer::text("b/a")),
              std::make_pair(op::open_("a/b/../c"), answer::did(false)),
              std::make_pair(op::exists_("a/c"), answer::did(true)),
              std::make_pair(op::rel("a/b"), answer::text("a/b")),
              std::make_pair(op::canon("a/./b"), answer::text("")),
              std::make_pair(op::isfile("a/b"), answer::did(false)),
              std::make_pair(op::rename_("a/c", "b/a"), answer::did(false)),
              std::make_pair(op::isfile("a/b/.."), answer::did(false)),
              std::make_pair(op::trycanon("./"), answer::text("@/home")),
              std::make_pair(op::trywrite(".", ""), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home"))}),
          List<std::pair<op, answer>>::of({
              std::make_pair(op::exists_("a/b"), answer::did(false)),
              std::make_pair(op::trywrite(".", ""), answer::did(false)),
              std::make_pair(op::makefolder("b/a"), answer::did(true)),
              std::make_pair(op::makefolder("b"), answer::did(true)),
              std::make_pair(op::makefolder("./"), answer::did(true)),
              std::make_pair(op::trywrite("../home/a/b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::entries("a/./b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("../home/a"), answer::did(true)),
              std::make_pair(op::makefolder("../home"), answer::did(true)),
              std::make_pair(op::makefolder("a/b"), answer::did(true)),
              std::make_pair(op::removefolder("../a"), answer::did(true)),
              std::make_pair(op::abs("a/b"), answer::text("@/home/a/b")),
              std::make_pair(op::rel("a/."), answer::text("a")),
              std::make_pair(op::tryread("a/b/c"), answer::nothing()),
              std::make_pair(op::entries(".."),
                             answer::names(List<std::string>::cons(
                                 "home", List<std::string>::nil()))),
              std::make_pair(op::removefolder("b/c"), answer::did(true)),
              std::make_pair(op::write_("a/", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::copy_("a/b/c", "a/b/c"), answer::did(false)),
              std::make_pair(op::isfolder("c"), answer::did(false)),
              std::make_pair(op::makefolder("b/c"), answer::did(true)),
              std::make_pair(op::append_("../a", ""), answer::did(true)),
              std::make_pair(op::isfolder("a/../a/b"), answer::did(true)),
              std::make_pair(op::tryremove("a/b/c"), answer::did(false)),
              std::make_pair(op::write_("b/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::makefolder("a/b/"), answer::did(true)),
              std::make_pair(op::trycanon("b"), answer::text("@/home/b")),
              std::make_pair(op::tryread("a/b"), answer::nothing()),
              std::make_pair(op::new_("b/c"), answer::did(false)),
              std::make_pair(op::makefolder("a"), answer::did(true)),
              std::make_pair(op::makefolder("b/c"), answer::did(true)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::exists_("a/.b"), answer::did(false)),
              std::make_pair(op::tryentries("a/../b"),
                             answer::names(List<std::string>::cons(
                                 "a", List<std::string>::cons(
                                          "c", List<std::string>::nil())))),
              std::make_pair(op::write_("../home", "x"), answer::did(false)),
              std::make_pair(op::write_("a/./b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryentries("c/../c"), answer::nothing()),
              std::make_pair(op::write_(".", "some bytes"), answer::did(false)),
              std::make_pair(op::tryread("a/"), answer::nothing()),
              std::make_pair(op::tryabs("a/b/../c"),
                             answer::text("@/home/a/b/../c")),
              std::make_pair(op::makefolder("a/b/"), answer::did(true)),
              std::make_pair(op::isfile("../b/c"), answer::did(false)),
              std::make_pair(op::copy_("a/c", "../b/"), answer::did(false)),
              std::make_pair(op::tryappend(".", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::makefolder("a/b/.."), answer::did(true)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryread("a/../b"), answer::nothing()),
              std::make_pair(op::read_("a/b"), answer::did(false)),
              std::make_pair(op::isfile(""), answer::did(false)),
              std::make_pair(op::rel("./"), answer::text(".")), std::make_pair(
                                                                    op::entries(
                                                                        "b/c"),
                                                                    answer::names(
                                                                        List<
                                                                            std::string>::nil())),
              std::make_pair(op::append_("b/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::entries("..."),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::read_(""), answer::did(false)), std::make_pair(
                                                                     op::size(
                                                                         "../home"),
                                                                     answer::number(std::optional<int64_t>())),
              std::make_pair(op::read_("a/"), answer::did(false)),
              std::make_pair(op::entries("a/../a/b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryread("../home/a/b"), answer::nothing()),
              std::make_pair(op::isfile("../b/c"), answer::did(false)),
              std::make_pair(op::isfile("b/c"), answer::did(false)),
              std::make_pair(op::canon("c"), answer::text("")),
              std::make_pair(op::isfolder("../b/"), answer::did(false)),
              std::make_pair(op::makefolder("../home/a"), answer::did(true)),
              std::make_pair(op::tryappend("", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryread("./a"), answer::nothing()),
              std::make_pair(op::open_("../b/"), answer::did(false)),
              std::make_pair(op::remove_("a//b"), answer::did(false)),
              std::make_pair(op::canon("b"), answer::text("@/home/b")),
              std::make_pair(op::copy_("b/a", "a/b"), answer::did(false)),
              std::make_pair(op::entries("a/.b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::write_("b", "x"), answer::did(false)),
              std::make_pair(op::trywrite("a/c", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::tryentries("c"), answer::nothing()),
              std::make_pair(op::write_("a", "x"), answer::did(false)),
              std::make_pair(op::rename_("a/.b", "../a"), answer::did(false)),
              std::make_pair(op::tryentries("c"), answer::nothing()),
              std::make_pair(op::makefolder("a/./b"), answer::did(true)),
              std::make_pair(op::rename_("a/c", "a/b/c"), answer::did(true)),
              std::make_pair(op::rename_("b", "a/b/c"), answer::did(false)),
              std::make_pair(op::abs("a/b/../c"),
                             answer::text("@/home/a/b/../c")),
              std::make_pair(op::makefolder("a/b/c"), answer::did(false)),
              std::make_pair(op::canon("a"), answer::text("@/home/a")),
              std::make_pair(op::open_("../home/a/b"), answer::did(false)),
              std::make_pair(op::makefolder("a/c"), answer::did(true)),
              std::make_pair(op::tryrel("a/b/c"), answer::text("a/b/c")),
              std::make_pair(op::append_("../a", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::tryappend("a//b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::rename_("c", "a/../b"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryappend("a/", "x"), answer::did(false)),
              std::make_pair(op::append_("b/a", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::read_("../home/a"), answer::did(false)),
              std::make_pair(op::rel("../home"), answer::text(".")),
              std::make_pair(op::tryread("a"), answer::nothing()),
              std::make_pair(op::removefolder("b/c"), answer::did(true)),
              std::make_pair(op::new_("c/../c"), answer::did(false)),
              std::make_pair(op::isfolder("./"), answer::did(true)),
              std::make_pair(op::exists_("c"), answer::did(false)),
              std::make_pair(op::abs("a//b"), answer::text("@/home/a//b")),
              std::make_pair(op::tryrel("b/a"), answer::text("b/a")),
              std::make_pair(op::append_("...", ""), answer::did(true)),
              std::make_pair(op::canon("a/c"), answer::text("@/home/a/c")),
              std::make_pair(op::tryappend("a", "x"), answer::did(false)),
              std::make_pair(op::rename_("b/a", "b"), answer::did(false)),
              std::make_pair(op::tryabs("a/b/../c"),
                             answer::text("@/home/a/b/../c")),
              std::make_pair(op::open_("a/.b"), answer::did(true)),
              std::make_pair(op::trywrite("..", "x"), answer::did(false)),
              std::make_pair(op::tryremove("a/b"), answer::did(false)),
              std::make_pair(op::isfolder("b"), answer::did(true)),
              std::make_pair(op::tryappend("./", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::abs("../home"),
                             answer::text("@/home/../home")),
              std::make_pair(op::write_("a/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::canon("./"), answer::text("@/home")),
              std::make_pair(op::open_("a//b"), answer::did(false)),
              std::make_pair(op::remove_("../b/c"), answer::did(false)),
              std::make_pair(op::write_("../home", "x"), answer::did(false)),
              std::make_pair(op::trycanon("b/c"), answer::nothing()),
              std::make_pair(op::makefolder("a/."), answer::did(true)),
              std::make_pair(op::makefolder("a/b"), answer::did(true)),
              std::make_pair(op::isfile("b/c"), answer::did(false)),
              std::make_pair(op::isfile("a/"), answer::did(false)),
              std::make_pair(op::open_("..."), answer::did(true)),
              std::make_pair(op::isfolder("../home"), answer::did(true)),
              std::make_pair(op::canon("a/c"), answer::text("@/home/a/c")),
              std::make_pair(op::entries(".."),
                             answer::names(List<std::string>::cons(
                                 "a", List<std::string>::cons(
                                          "home", List<std::string>::nil())))),
              std::make_pair(op::open_("a"), answer::did(false)),
              std::make_pair(op::canon("a/b/"), answer::text("@/home/a/b")),
              std::make_pair(op::rename_("a/../a/b", "../home/a"),
                             answer::did(false)),
              std::make_pair(op::tryread("a/"), answer::nothing()),
              std::make_pair(op::trycanon("a/../a/b"),
                             answer::text("@/home/a/b")),
              std::make_pair(op::makefolder("a/."), answer::did(true)),
              std::make_pair(op::tryappend("a/c", ""), answer::did(false)),
              std::make_pair(op::removefolder("./a"), answer::did(true)),
              std::make_pair(op::tryread("b/c"), answer::nothing()),
              std::make_pair(op::isfile("a/b"), answer::did(false)),
              std::make_pair(op::entries("."),
                             answer::names(List<std::string>::cons(
                                 "...", List<std::string>::cons(
                                            "b", List<std::string>::nil())))),
              std::make_pair(op::tryread("a/./b"), answer::nothing()),
              std::make_pair(op::tryabs("a"), answer::text("@/home/a")),
              std::make_pair(op::removefolder("c"), answer::did(true)),
              std::make_pair(op::open_("c/../c"), answer::did(false)),
              std::make_pair(op::tryremove("a/b/../c"), answer::did(false)),
              std::make_pair(op::abs("a/"), answer::text("@/home/a/")),
              std::make_pair(op::new_("a/b/../c"), answer::did(false)),
              std::make_pair(op::trywrite("a", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::makefolder(""), answer::did(false))}),
          List<std::pair<op, answer>>::of({
              std::make_pair(op::new_("."), answer::did(false)), std::make_pair(
                                                                     op::tryappend(
                                                                         "a/b",
                                                                         "some bytes"),
                                                                     answer::did(
                                                                         false)),
              std::make_pair(op::read_("a/c"), answer::did(false)),
              std::make_pair(op::canon("a/b/c"), answer::text("")),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::abs("."), answer::text("@/home/.")),
              std::make_pair(op::tryentries("c"), answer::nothing()),
              std::make_pair(op::write_("../home/a", ""), answer::did(true)),
              std::make_pair(op::tryread("a/b/.."), answer::nothing()),
              std::make_pair(op::tryremove("a"), answer::did(true)),
              std::make_pair(op::new_("b"), answer::did(true)),
              std::make_pair(op::isfolder("a"), answer::did(false)),
              std::make_pair(op::trywrite("a/b/c", "x"), answer::did(false)),
              std::make_pair(op::isfolder("a/.b"), answer::did(false)),
              std::make_pair(op::open_("a/../b"), answer::did(false)),
              std::make_pair(op::makefolder("../a"), answer::did(true)),
              std::make_pair(op::tryread("./"), answer::nothing()),
              std::make_pair(op::append_("a/./b", "x"), answer::did(false)),
              std::make_pair(op::makefolder("../a"), answer::did(true)),
              std::make_pair(op::append_("a/c", ""), answer::did(false)),
              std::make_pair(op::rel("b"), answer::text("b")), std::make_pair(
                                                                   op::tryappend(
                                                                       "...",
                                                                       "some bytes"),
                                                                   answer::did(
                                                                       true)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::removefolder("..."), answer::did(true)),
              std::make_pair(op::tryabs("../home"),
                             answer::text("@/home/../home")),
              std::make_pair(op::tryread("../home"), answer::nothing()),
              std::make_pair(op::remove_("b/a"), answer::did(false)),
              std::make_pair(op::size("a/../a/b"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::read_(".."), answer::did(false)),
              std::make_pair(op::trywrite("..", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::abs("a/b"), answer::text("@/home/a/b")),
              std::make_pair(op::tryappend("a/.", ""), answer::did(false)),
              std::make_pair(op::copy_("a", "a/b"), answer::did(false)),
              std::make_pair(op::abs("a/b/c"), answer::text("@/home/a/b/c")),
              std::make_pair(op::isfile("a/b"), answer::did(false)),
              std::make_pair(op::makefolder("a/b/c"), answer::did(true)),
              std::make_pair(op::makefolder("b/c"), answer::did(false)),
              std::make_pair(op::canon("b/a"), answer::text("")),
              std::make_pair(op::tryread("a/b/.."), answer::nothing()),
              std::make_pair(op::entries("../a"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::rename_("b", "b/c"), answer::did(false)),
              std::make_pair(op::makefolder("a/b/../c"), answer::did(true)),
              std::make_pair(op::removefolder("a/c"), answer::did(true)),
              std::make_pair(op::abs("b/a"), answer::text("@/home/b/a")),
              std::make_pair(op::makefolder("a/b"), answer::did(true)),
              std::make_pair(op::read_("a/b/"), answer::did(false)),
              std::make_pair(op::tryentries("b"), answer::nothing()),
              std::make_pair(op::isfolder("a/b/"), answer::did(true)),
              std::make_pair(op::abs("../home/a/b"),
                             answer::text("@/home/../home/a/b")),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::write_("../a", "x"), answer::did(false)),
              std::make_pair(op::isfolder("c/../c"), answer::did(false)),
              std::make_pair(op::canon("../home"), answer::text("@/home")),
              std::make_pair(op::tryremove("c/../c"), answer::did(false)),
              std::make_pair(op::write_("a/c", "x"), answer::did(true)),
              std::make_pair(op::canon(".."), answer::text("@")),
              std::make_pair(op::isfolder("b"), answer::did(false)),
              std::make_pair(op::rename_("a/b", "b"), answer::did(false)),
              std::make_pair(op::rename_("b/c", "c/../c"), answer::did(false)),
              std::make_pair(op::tryabs("../b/c"),
                             answer::text("@/home/../b/c")),
              std::make_pair(op::tryappend("../b/", ""), answer::did(false)),
              std::make_pair(op::open_("a/b"), answer::did(false)),
              std::make_pair(op::makefolder("a"), answer::did(true)),
              std::make_pair(op::abs("a/c"), answer::text("@/home/a/c")),
              std::make_pair(op::makefolder("a"), answer::did(true)),
              std::make_pair(op::tryentries("a/../a/b"),
                             answer::names(List<std::string>::cons(
                                 "c", List<std::string>::nil()))),
              std::make_pair(op::tryappend("a/.", ""), answer::did(false)),
              std::make_pair(op::makefolder("a/.b"), answer::did(true)),
              std::make_pair(op::rel("a/"), answer::text("a")),
              std::make_pair(op::removefolder("a/../a/b"), answer::did(true)),
              std::make_pair(op::rename_("../b/c", "a/b"), answer::did(false)),
              std::make_pair(op::tryread("c"), answer::nothing()),
              std::make_pair(op::exists_("a/."), answer::did(true)),
              std::make_pair(op::size("a/./b"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::tryread("b/a"), answer::nothing()),
              std::make_pair(op::isfile("b"), answer::did(true)),
              std::make_pair(op::trywrite("a/../a/b", ""), answer::did(true)),
              std::make_pair(op::write_("b", ""), answer::did(true)),
              std::make_pair(op::rename_("a/b/../c", "a/.b"),
                             answer::did(false)),
              std::make_pair(op::entries("a/b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::size("a/b/"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(
                  op::entries("a/."),
                  answer::names(List<std::string>::of({".b", "b", "c"}))),
              std::make_pair(op::makefolder("a/."), answer::did(true)),
              std::make_pair(op::trywrite("a/b", ""), answer::did(true)),
              std::make_pair(op::new_("a/../a/b"), answer::did(false)),
              std::make_pair(op::tryappend("b/c", ""), answer::did(false)),
              std::make_pair(op::abs("b/a"), answer::text("@/home/b/a")),
              std::make_pair(op::tryabs("../home/a"),
                             answer::text("@/home/../home/a")),
              std::make_pair(op::read_("a/../b"), answer::text("")),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::exists_("..."), answer::did(false)),
              std::make_pair(op::tryremove("a/b"), answer::did(true)),
              std::make_pair(op::entries("a"),
                             answer::names(List<std::string>::cons(
                                 ".b", List<std::string>::cons(
                                           "c", List<std::string>::nil())))),
              std::make_pair(op::entries("a/b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::canon("a/../b"), answer::text("@/home/b")),
              std::make_pair(op::makefolder("a/b"), answer::did(true)),
              std::make_pair(op::tryremove("b/a"), answer::did(false)),
              std::make_pair(op::rel("../a"), answer::text("../a")),
              std::make_pair(op::write_("a/b/", ""), answer::did(false)),
              std::make_pair(op::entries("b/a"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::canon("a/c"), answer::text("@/home/a/c")),
              std::make_pair(op::abs("a/."), answer::text("@/home/a/.")),
              std::make_pair(op::tryentries("."),
                             answer::names(List<std::string>::cons(
                                 "a", List<std::string>::cons(
                                          "b", List<std::string>::nil())))),
              std::make_pair(op::tryread("a/b/c"), answer::nothing()),
              std::make_pair(op::trywrite("c", ""), answer::did(true)),
              std::make_pair(op::tryabs("./a"), answer::text("@/home/./a")),
              std::make_pair(op::remove_("b/a"), answer::did(false)),
              std::make_pair(op::tryappend("../a", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::entries("a/.b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::isfolder("a/b/../c"), answer::did(false)),
              std::make_pair(op::write_("../home", "x"), answer::did(false)),
              std::make_pair(op::new_("a//b"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::isfile("b"), answer::did(true)),
              std::make_pair(op::canon("a/b/c"), answer::text("")),
              std::make_pair(op::tryread("../home/a"), answer::nothing()),
              std::make_pair(op::rel("a"), answer::text("a")),
              std::make_pair(op::write_("b/c", "x"), answer::did(false)),
              std::make_pair(op::tryread("c/../c"), answer::nothing()),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryremove("a/b"), answer::did(true)),
              std::make_pair(op::tryremove("a//b"), answer::did(false)),
              std::make_pair(op::rename_("b/a", "c"), answer::did(false)),
              std::make_pair(op::exists_(".."), answer::did(true)),
              std::make_pair(op::entries("a"),
                             answer::names(List<std::string>::cons(
                                 ".b", List<std::string>::cons(
                                           "c", List<std::string>::nil())))),
              std::make_pair(op::open_("../home"), answer::did(false)),
              std::make_pair(op::canon("a/c"), answer::text("@/home/a/c")),
              std::make_pair(op::tryread("./"), answer::nothing()),
              std::make_pair(op::trywrite("a/../a/b", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::tryrel("..."), answer::text("...")),
              std::make_pair(op::write_("b", ""), answer::did(true)),
              std::make_pair(op::isfile("a/b/../c"), answer::did(false)),
              std::make_pair(op::tryread("b"), answer::text("")),
              std::make_pair(op::remove_("b"), answer::did(false)),
              std::make_pair(op::tryentries("c/../c"), answer::nothing()),
              std::make_pair(op::write_("a//b", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::isfile("b"), answer::did(false)),
              std::make_pair(op::canon("a/."), answer::text("@/home/a"))}),
          List<std::pair<op, answer>>::of({
              std::make_pair(op::tryremove("b/a"), answer::did(false)),
              std::make_pair(op::rename_("a/../b", "..."), answer::did(false)),
              std::make_pair(op::new_("b"), answer::did(true)),
              std::make_pair(op::isfile("a/b/c"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::rel("c"), answer::text("c")),
              std::make_pair(op::write_("a/../b", "x"), answer::did(false)),
              std::make_pair(op::size(""),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::tryentries("a/b"), answer::nothing()),
              std::make_pair(op::tryappend("a", "x"), answer::did(true)),
              std::make_pair(op::rename_("b", "a/./b"), answer::did(false)),
              std::make_pair(op::write_("a/./b", ""), answer::did(false)),
              std::make_pair(op::tryread("b"), answer::text("")),
              std::make_pair(op::exists_("a/../b"), answer::did(false)),
              std::make_pair(op::tryentries("../home"),
                             answer::names(List<std::string>::cons(
                                 "a", List<std::string>::cons(
                                          "b", List<std::string>::nil())))),
              std::make_pair(op::write_("a/b/c", "x"), answer::did(false)),
              std::make_pair(op::rename_("a/c", "a/b"), answer::did(false)),
              std::make_pair(op::write_("a", "some bytes"), answer::did(true)),
              std::make_pair(op::tryremove("c"), answer::did(false)),
              std::make_pair(op::canon("b/a"), answer::text("")),
              std::make_pair(op::rename_("a/b", "a/./b"), answer::did(false)),
              std::make_pair(op::tryread("a/c"), answer::nothing()),
              std::make_pair(op::write_("a/b/", "x"), answer::did(false)),
              std::make_pair(op::write_("a/b/..", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::trywrite("a/b", ""), answer::did(false)),
              std::make_pair(op::rename_("../a", "a/.b"), answer::did(false)),
              std::make_pair(op::tryread("c/../c"), answer::nothing()),
              std::make_pair(op::rename_("c", "a/../b"), answer::did(false)),
              std::make_pair(op::trycanon("./a"), answer::text("@/home/a")),
              std::make_pair(op::tryentries("a/../a/b"), answer::nothing()),
              std::make_pair(op::canon("c"), answer::text("")),
              std::make_pair(op::isfile("b/c"), answer::did(false)),
              std::make_pair(op::isfolder("b/c"), answer::did(false)),
              std::make_pair(op::read_("a/../a/b"), answer::did(false)),
              std::make_pair(op::rename_("../b/c", "a"), answer::did(false)),
              std::make_pair(op::tryabs("a"), answer::text("@/home/a")),
              std::make_pair(op::trywrite("a", ""), answer::did(true)),
              std::make_pair(op::write_("a/../a/b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryabs("./"), answer::text("@/home/./")),
              std::make_pair(op::makefolder("b/a"), answer::did(false)),
              std::make_pair(op::copy_("a/b/..", "b"), answer::did(false)),
              std::make_pair(op::canon("b/a"), answer::text("")),
              std::make_pair(op::makefolder("b/a"), answer::did(false)),
              std::make_pair(op::removefolder("b"), answer::did(true)),
              std::make_pair(op::tryabs("../home"),
                             answer::text("@/home/../home")),
              std::make_pair(op::isfile("a/b/"), answer::did(false)),
              std::make_pair(op::trywrite("../home/a/b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::exists_("a/"), answer::did(false)),
              std::make_pair(op::isfile(".."), answer::did(false)),
              std::make_pair(op::entries("a/../a/b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryread("a/."), answer::nothing()),
              std::make_pair(op::canon("b/c"), answer::text("")),
              std::make_pair(op::makefolder("c"), answer::did(true)),
              std::make_pair(op::tryappend("a/b/../c", ""), answer::did(false)),
              std::make_pair(op::open_("a/../b"), answer::did(false)),
              std::make_pair(op::rename_("a/b/../c", "a/../a/b"),
                             answer::did(false)),
              std::make_pair(op::entries("a/./b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::read_("../home/a/b"), answer::did(false)),
              std::make_pair(op::new_("c/../c"), answer::did(false)),
              std::make_pair(op::tryread("a"), answer::text("")),
              std::make_pair(op::write_("a/b/c", ""), answer::did(false)),
              std::make_pair(op::tryread("a"), answer::text("")),
              std::make_pair(op::tryread("."), answer::nothing()),
              std::make_pair(op::tryread("a/."), answer::nothing()),
              std::make_pair(op::copy_("c", "a/c"), answer::did(false)),
              std::make_pair(op::canon("../home/a"), answer::text("@/home/a")),
              std::make_pair(op::canon(".."), answer::text("@")),
              std::make_pair(op::rel("../home"), answer::text(".")),
              std::make_pair(op::makefolder("a/./b"), answer::did(false)),
              std::make_pair(op::tryappend("../b/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::removefolder("../a"), answer::did(true)),
              std::make_pair(op::tryentries("../b/c"), answer::nothing()),
              std::make_pair(op::rename_("c/../c", "a"), answer::did(false)),
              std::make_pair(op::trywrite("../home/a/b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryread("a/./b"), answer::nothing()),
              std::make_pair(op::tryappend("...", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::isfile("../a"), answer::did(false)),
              std::make_pair(op::tryappend("../home/a", "x"),
                             answer::did(true)),
              std::make_pair(op::entries("../b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("a/b/c"), answer::did(false)),
              std::make_pair(op::rename_("b", "b"), answer::did(false)),
              std::make_pair(op::size("a/../b"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::rename_("a/c", "b/a"), answer::did(false)),
              std::make_pair(op::trywrite("b/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::entries("a/../a/b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryread("a/b/c"), answer::nothing()),
              std::make_pair(op::size("../b/"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::makefolder("a/."), answer::did(false)),
              std::make_pair(op::isfile("."), answer::did(false)),
              std::make_pair(op::rename_("./a", "a/b"), answer::did(false)),
              std::make_pair(op::remove_("b/a"), answer::did(false)),
              std::make_pair(op::makefolder(".."), answer::did(true)),
              std::make_pair(op::trywrite("a/.b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::read_("../home"), answer::did(false)),
              std::make_pair(op::tryread("b/a"), answer::nothing()),
              std::make_pair(op::makefolder("./a"), answer::did(false)),
              std::make_pair(op::isfolder("a/b/"), answer::did(false)),
              std::make_pair(op::trywrite("a/./b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::new_("a/b/c"), answer::did(false)),
              std::make_pair(op::makefolder("c"), answer::did(true)),
              std::make_pair(op::rename_("a/b/../c", "a"), answer::did(false)),
              std::make_pair(op::tryabs("../home"),
                             answer::text("@/home/../home")),
              std::make_pair(op::size("./"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::makefolder("a/b/c"), answer::did(false)),
              std::make_pair(op::write_("./a", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::rename_("../home/a/b", "b/a"),
                             answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryappend("a/", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::append_("../b/c", "x"), answer::did(false)),
              std::make_pair(op::tryremove("a/c"), answer::did(false)),
              std::make_pair(op::size("a/b/c"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::remove_("./a"), answer::did(false)),
              std::make_pair(op::tryappend("a/b", "x"), answer::did(false)),
              std::make_pair(op::append_("a/", ""), answer::did(false)),
              std::make_pair(op::tryappend("../home", "x"), answer::did(false)),
              std::make_pair(op::trywrite("c", "x"), answer::did(false)),
              std::make_pair(op::tryread("../home/a/b"), answer::nothing()),
              std::make_pair(op::isfolder("a/b/c"), answer::did(false)),
              std::make_pair(op::isfile("a/b/.."), answer::did(false)),
              std::make_pair(op::isfolder("a"), answer::did(false)),
              std::make_pair(op::rename_("a/./b", "a/b"), answer::did(false)),
              std::make_pair(op::makefolder("."), answer::did(true)),
              std::make_pair(op::isfolder("./a"), answer::did(false)),
              std::make_pair(op::tryentries("a"), answer::nothing()),
              std::make_pair(op::read_("b/a"), answer::did(false)),
              std::make_pair(op::tryread("a/."), answer::nothing()),
              std::make_pair(op::makefolder("a/c"), answer::did(true)),
              std::make_pair(op::canon("b"), answer::text("")),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::makefolder("b"), answer::did(true)),
              std::make_pair(op::makefolder("b"), answer::did(true)),
              std::make_pair(
                  op::entries("./"),
                  answer::names(List<std::string>::of({"...", "a", "b", "c"}))),
              std::make_pair(op::rename_("a/b", "b/a"), answer::did(false)),
              std::make_pair(op::write_("c/../c", ""), answer::did(false)),
              std::make_pair(op::read_("../home/a"), answer::did(false)),
              std::make_pair(op::tryread("a/b/../c"), answer::nothing()),
              std::make_pair(op::write_("a/.", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::canon("a/../a/b"), answer::text("")),
              std::make_pair(op::makefolder("a/b/c"), answer::did(true)),
              std::make_pair(op::isfile("./"), answer::did(false)),
              std::make_pair(op::write_("..", "some bytes"),
                             answer::did(false))}),
          List<std::pair<op, answer>>::of({
              std::make_pair(op::canon("a"), answer::text("")), std::make_pair(
                                                                    op::tryabs(
                                                                        "c/../c"),
                                                                    answer::text(
                                                                        "@/home/c/../c")),
              std::make_pair(op::canon("b/a"), answer::text("")),
              std::make_pair(op::tryappend("a/b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::read_("a/c"), answer::did(false)),
              std::make_pair(op::tryentries("../home"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryread("b"), answer::nothing()),
              std::make_pair(op::tryappend("../home", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::remove_("a/b/c"), answer::did(false)),
              std::make_pair(op::rename_("a/b/c", "c"), answer::did(false)),
              std::make_pair(op::makefolder("b"), answer::did(true)),
              std::make_pair(op::exists_("a/."), answer::did(false)),
              std::make_pair(op::open_("a"), answer::did(true)),
              std::make_pair(op::tryread("./"), answer::nothing()),
              std::make_pair(op::rename_("b/a", "c"), answer::did(false)),
              std::make_pair(op::rename_("b/a", "../home/a"),
                             answer::did(false)),
              std::make_pair(op::write_("", "some bytes"), answer::did(false)),
              std::make_pair(op::isfile("b/c"), answer::did(false)),
              std::make_pair(op::tryappend("b/a", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::tryappend("b/c", "x"), answer::did(true)),
              std::make_pair(op::tryread("b/a"), answer::text("some bytes")),
              std::make_pair(op::tryread("a/./b"), answer::nothing()),
              std::make_pair(op::exists_("c/../c"), answer::did(false)),
              std::make_pair(op::makefolder("a/b/"), answer::did(false)),
              std::make_pair(op::copy_("a/b/c", "../home/a/b"),
                             answer::did(false)),
              std::make_pair(op::tryabs("a/b/c"), answer::text("@/home/a/b/c")),
              std::make_pair(op::makefolder("."), answer::did(true)),
              std::make_pair(op::rel("b/c"), answer::text("b/c")),
              std::make_pair(op::size("b"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::remove_("../home/a"), answer::did(false)),
              std::make_pair(op::tryentries("a/b/c"), answer::nothing()),
              std::make_pair(op::makefolder("a/b"), answer::did(true)),
              std::make_pair(op::tryappend("a/../b", "x"), answer::did(false)),
              std::make_pair(op::tryremove("b"), answer::did(false)),
              std::make_pair(op::makefolder("a"), answer::did(true)),
              std::make_pair(op::tryappend("a/b/c", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::entries("c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::rel("../home/a"), answer::text("a")),
              std::make_pair(op::makefolder("a/../a/b"), answer::did(true)),
              std::make_pair(op::tryappend("../home/a/b", ""),
                             answer::did(false)),
              std::make_pair(op::entries("b"),
                             answer::names(List<std::string>::cons(
                                 "a", List<std::string>::cons(
                                          "c", List<std::string>::nil())))),
              std::make_pair(op::makefolder("a/b/"), answer::did(true)),
              std::make_pair(op::entries("c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("a/."), answer::did(true)),
              std::make_pair(op::write_("../home/a", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryabs("a/./b"), answer::text("@/home/a/./b")),
              std::make_pair(op::tryremove("../b/c"), answer::did(false)),
              std::make_pair(op::tryabs("b/c"), answer::text("@/home/b/c")),
              std::make_pair(op::tryappend("a/", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryrel("c"), answer::text("c")),
              std::make_pair(op::rename_("../home/a/b", "c"),
                             answer::did(true)),
              std::make_pair(op::tryrel("a/../a/b"), answer::text("a/b")),
              std::make_pair(op::makefolder("a"), answer::did(true)),
              std::make_pair(op::isfolder("../home"), answer::did(true)),
              std::make_pair(op::open_("../b/"), answer::did(false)),
              std::make_pair(op::rel("a/./b"), answer::text("a/b")),
              std::make_pair(op::makefolder("a/c"), answer::did(true)),
              std::make_pair(op::tryabs("a/b/c"), answer::text("@/home/a/b/c")),
              std::make_pair(op::size("a/b"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::write_("a/b/", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::entries("a"),
                             answer::names(List<std::string>::cons(
                                 "c", List<std::string>::nil()))),
              std::make_pair(op::read_("../home"), answer::did(false)),
              std::make_pair(op::new_("a/c"), answer::did(false)),
              std::make_pair(op::remove_("../b/c"), answer::did(false)),
              std::make_pair(op::entries("a/."),
                             answer::names(List<std::string>::cons(
                                 "c", List<std::string>::nil()))),
              std::make_pair(op::makefolder("c"), answer::did(true)),
              std::make_pair(op::canon("c"), answer::text("@/home/c")),
              std::make_pair(op::entries("a/b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryread("a/c"), answer::nothing()),
              std::make_pair(op::new_("a/../a/b"), answer::did(true)),
              std::make_pair(op::write_("../b/c", ""), answer::did(false)),
              std::make_pair(op::copy_("../home", ""), answer::did(false)),
              std::make_pair(op::read_("b/a"), answer::text("some bytes")),
              std::make_pair(op::write_("a/", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::makefolder("./a"), answer::did(true)),
              std::make_pair(op::entries("..."),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::trycanon("b"), answer::text("@/home/b")),
              std::make_pair(op::remove_("a//b"), answer::did(false)),
              std::make_pair(op::write_("../a", "x"), answer::did(true)),
              std::make_pair(op::rel("b"), answer::text("b")), std::make_pair(
                                                                   op::write_(
                                                                       "a/../b",
                                                                       "some bytes"),
                                                                   answer::did(
                                                                       false)),
              std::make_pair(op::open_("../home/a/b"), answer::did(true)),
              std::make_pair(op::remove_("..."), answer::did(false)),
              std::make_pair(
                  op::size("../home/a/b"),
                  answer::number(std::make_optional<int64_t>(INT64_C(0)))),
              std::make_pair(op::trycanon("../a"), answer::text("@/a")),
              std::make_pair(op::makefolder("c"), answer::did(true)),
              std::make_pair(op::tryentries("../home/a/b"), answer::nothing()),
              std::make_pair(op::makefolder("a/b/../c"), answer::did(false)),
              std::make_pair(op::rel("../home/a"), answer::text("a")),
              std::make_pair(op::write_("../home/a/b", "x"), answer::did(true)),
              std::make_pair(op::trywrite("b/a", ""), answer::did(true)),
              std::make_pair(op::isfolder("../home/a"), answer::did(true)),
              std::make_pair(op::tryread("../b/"), answer::nothing()),
              std::make_pair(op::tryremove("a/c"), answer::did(true)),
              std::make_pair(op::tryabs("b"), answer::text("@/home/b")),
              std::make_pair(op::canon("../home"), answer::text("@/home")),
              std::make_pair(op::makefolder(".."), answer::did(true)),
              std::make_pair(op::open_("b/a"), answer::did(true)),
              std::make_pair(op::exists_("a"), answer::did(true)),
              std::make_pair(op::tryread("a/b/"), answer::nothing()),
              std::make_pair(op::makefolder("b/c"), answer::did(false)),
              std::make_pair(op::tryappend("", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::makefolder("b"), answer::did(true)),
              std::make_pair(op::makefolder(""), answer::did(false)),
              std::make_pair(op::abs("b/c"), answer::text("@/home/b/c")),
              std::make_pair(op::exists_("../b/c"), answer::did(false)),
              std::make_pair(op::rename_("a//b", "../a"), answer::did(true)),
              std::make_pair(op::new_("../b/c"), answer::did(false)),
              std::make_pair(op::append_(".", ""), answer::did(false)),
              std::make_pair(op::tryread("a/."), answer::nothing()),
              std::make_pair(op::copy_("../b/", ""), answer::did(false)),
              std::make_pair(op::append_("a/b/c", ""), answer::did(false)),
              std::make_pair(op::tryremove("a/../b"), answer::did(false)),
              std::make_pair(op::rel("b/a"), answer::text("b/a")),
              std::make_pair(op::entries("c"),
                             answer::names(List<std::string>::cons(
                                 "c", List<std::string>::nil()))),
              std::make_pair(op::trycanon("./"), answer::text("@/home")),
              std::make_pair(op::size("..."),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::tryread("../b/c"), answer::nothing()),
              std::make_pair(op::trywrite("./a", ""), answer::did(false)),
              std::make_pair(op::rel("a/b"), answer::text("a/b")),
              std::make_pair(op::tryread("../home/a"), answer::nothing()),
              std::make_pair(
                  op::tryentries("./"),
                  answer::names(List<std::string>::of({"a", "b", "c"}))),
              std::make_pair(op::makefolder("./"), answer::did(true)),
              std::make_pair(op::makefolder("..."), answer::did(true)),
              std::make_pair(
                  op::entries("../home"),
                  answer::names(List<std::string>::of({"...", "a", "b", "c"}))),
              std::make_pair(op::write_("b", ""), answer::did(false)),
              std::make_pair(op::tryrel("../a"), answer::text("../a")),
              std::make_pair(op::exists_("a/../b"), answer::did(true)),
              std::make_pair(op::remove_("a/../a/b"), answer::did(false)),
              std::make_pair(op::tryappend("a", ""), answer::did(false)),
              std::make_pair(op::size("c"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::append_("../b/", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryrel("c/../c"), answer::text("c")),
              std::make_pair(op::makefolder("b"), answer::did(true)),
              std::make_pair(op::trycanon("a"), answer::text("@/home/a")),
              std::make_pair(op::exists_("b"), answer::did(true)),
              std::make_pair(op::read_("a/.b"), answer::did(false)),
              std::make_pair(op::trywrite("a/b/..", ""), answer::did(false)),
              std::make_pair(op::rename_("a/b", "a/b/../c"),
                             answer::did(false))}),
          List<std::pair<op, answer>>::of({
              std::make_pair(op::copy_("..", "a/b/../c"), answer::did(false)),
              std::make_pair(op::read_("./"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::abs("a/b/"), answer::text("@/home/a/b/")),
              std::make_pair(op::trywrite("a//b", "x"), answer::did(false)),
              std::make_pair(op::read_("a"), answer::did(false)),
              std::make_pair(op::trycanon("a/c"), answer::nothing()),
              std::make_pair(op::tryremove("c/../c"), answer::did(false)),
              std::make_pair(op::exists_("a"), answer::did(false)),
              std::make_pair(op::tryremove("a/c"), answer::did(false)),
              std::make_pair(op::append_("a/b/c", "x"), answer::did(false)),
              std::make_pair(op::write_("a/../b", "x"), answer::did(false)),
              std::make_pair(op::canon("b/c"), answer::text("")),
              std::make_pair(op::canon("a/b/c"), answer::text("")),
              std::make_pair(op::read_("a/b"), answer::did(false)),
              std::make_pair(op::isfile("a/."), answer::did(false)),
              std::make_pair(op::tryappend("a/../a/b", "x"),
                             answer::did(false)),
              std::make_pair(op::write_("./", "x"), answer::did(false)),
              std::make_pair(op::size("../home/a/b"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::tryremove("a"), answer::did(false)),
              std::make_pair(op::trywrite("a/", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryremove("a/c"), answer::did(false)),
              std::make_pair(op::rename_("c", "a/b"), answer::did(false)),
              std::make_pair(op::copy_("c/../c", "a/c"), answer::did(false)),
              std::make_pair(op::tryentries("b"), answer::nothing()),
              std::make_pair(op::write_("c/../c", ""), answer::did(false)),
              std::make_pair(op::write_("c", "some bytes"), answer::did(true)),
              std::make_pair(op::open_("c"), answer::did(true)),
              std::make_pair(op::canon("c"), answer::text("@/home/c")),
              std::make_pair(op::tryread("../a"), answer::nothing()),
              std::make_pair(op::canon("a/b/c"), answer::text("")),
              std::make_pair(op::trywrite("a/b", "x"), answer::did(false)),
              std::make_pair(op::open_("b/a"), answer::did(false)),
              std::make_pair(op::remove_("a"), answer::did(false)),
              std::make_pair(op::open_("a/./b"), answer::did(false)),
              std::make_pair(op::makefolder("../home/a/b"), answer::did(true)),
              std::make_pair(op::isfolder("../a"), answer::did(false)),
              std::make_pair(op::makefolder("a/./b"), answer::did(true)),
              std::make_pair(op::new_("a/../b"), answer::did(true)),
              std::make_pair(op::tryentries("a/."),
                             answer::names(List<std::string>::cons(
                                 "b", List<std::string>::nil()))),
              std::make_pair(op::makefolder("a/b/../c"), answer::did(true)),
              std::make_pair(op::trycanon("a/b/../c"),
                             answer::text("@/home/a/c")),
              std::make_pair(op::makefolder("b/c"), answer::did(false)),
              std::make_pair(op::rel("a/b/../c"), answer::text("a/c")),
              std::make_pair(op::entries("b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::rename_("c", "../a"), answer::did(true)),
              std::make_pair(op::makefolder("a/b/"), answer::did(true)),
              std::make_pair(op::trywrite("c/../c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::write_("c", "some bytes"), answer::did(true)),
              std::make_pair(op::exists_("a/.b"), answer::did(false)),
              std::make_pair(op::trywrite(".", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::makefolder("c"), answer::did(false)),
              std::make_pair(op::tryread("b"), answer::text("")),
              std::make_pair(op::trywrite("a/.", ""), answer::did(false)),
              std::make_pair(op::write_("a/c", ""), answer::did(false)),
              std::make_pair(op::isfolder("a/c"), answer::did(true)),
              std::make_pair(op::makefolder("../b/c"), answer::did(true)),
              std::make_pair(op::trywrite("b/c", "x"), answer::did(false)),
              std::make_pair(op::removefolder("a/c"), answer::did(true)),
              std::make_pair(op::isfolder("a/b"), answer::did(true)),
              std::make_pair(op::canon("a"), answer::text("@/home/a")),
              std::make_pair(op::trycanon("a//b"), answer::text("@/home/a/b")),
              std::make_pair(op::makefolder("a/c"), answer::did(true)),
              std::make_pair(op::tryremove("../home/a"), answer::did(false)),
              std::make_pair(op::append_("b/c", ""), answer::did(false)),
              std::make_pair(op::makefolder("a/c"), answer::did(true)),
              std::make_pair(op::entries("c/../c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::canon("a/b/c"), answer::text("")),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::new_(".."), answer::did(false)),
              std::make_pair(op::isfolder("a/b/"), answer::did(true)),
              std::make_pair(op::entries("a/"),
                             answer::names(List<std::string>::cons(
                                 "b", List<std::string>::cons(
                                          "c", List<std::string>::nil())))),
              std::make_pair(op::makefolder(".."), answer::did(true)),
              std::make_pair(op::tryappend("./", ""), answer::did(false)),
              std::make_pair(op::tryremove("c"), answer::did(true)),
              std::make_pair(op::entries("b/a"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("a"), answer::did(true)),
              std::make_pair(op::tryremove("a"), answer::did(false)),
              std::make_pair(op::makefolder("../b/"), answer::did(true)),
              std::make_pair(op::tryabs("a/c"), answer::text("@/home/a/c")),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::rename_("../a", "a/.b"), answer::did(true)),
              std::make_pair(op::exists_("a/b/"), answer::did(true)),
              std::make_pair(op::open_("a/../a/b"), answer::did(false)),
              std::make_pair(op::makefolder("../home/a"), answer::did(true)),
              std::make_pair(op::trywrite("a/b/", "x"), answer::did(false)),
              std::make_pair(op::makefolder("../b/"), answer::did(true)),
              std::make_pair(op::new_("../home/a/b"), answer::did(false)),
              std::make_pair(op::canon(".."), answer::text("@")),
              std::make_pair(op::isfile("a"), answer::did(false)),
              std::make_pair(op::write_("a/b/c", ""), answer::did(true)),
              std::make_pair(op::tryappend("a/c", ""), answer::did(false)),
              std::make_pair(op::trycanon("b/a"), answer::nothing()),
              std::make_pair(op::rename_("a/b", "./a"), answer::did(false)),
              std::make_pair(op::tryappend("../home", ""), answer::did(false)),
              std::make_pair(op::tryrel("./"), answer::text(".")),
              std::make_pair(op::trywrite("c/../c", "x"), answer::did(false)),
              std::make_pair(op::entries("c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("c"), answer::did(true)),
              std::make_pair(op::tryappend("a/../b", ""), answer::did(true)),
              std::make_pair(op::trycanon("a/b/"), answer::text("@/home/a/b")),
              std::make_pair(op::makefolder("b"), answer::did(false)),
              std::make_pair(op::makefolder("b/a"), answer::did(false)),
              std::make_pair(op::trywrite("a/.", ""), answer::did(false)),
              std::make_pair(op::exists_("./"), answer::did(true)),
              std::make_pair(op::entries("b/a"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("../home"), answer::did(true)),
              std::make_pair(op::write_("a/../a/b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::makefolder("a/./b"), answer::did(true)),
              std::make_pair(op::makefolder("./"), answer::did(true)),
              std::make_pair(op::canon("b/a"), answer::text("")),
              std::make_pair(op::makefolder("../home/a/b"), answer::did(true)),
              std::make_pair(op::open_("b/c"), answer::did(false)),
              std::make_pair(op::tryread("c"), answer::nothing()),
              std::make_pair(op::isfile(".."), answer::did(false)),
              std::make_pair(op::size("b/a"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::exists_(".."), answer::did(true)),
              std::make_pair(op::copy_("a/b/../c", "b"), answer::did(false)),
              std::make_pair(op::tryabs("b/c"), answer::text("@/home/b/c")),
              std::make_pair(op::copy_("a/b/c", "../b/"), answer::did(false)),
              std::make_pair(op::makefolder("c"), answer::did(true)),
              std::make_pair(op::isfile("a/c"), answer::did(false)),
              std::make_pair(op::tryread("c"), answer::nothing()),
              std::make_pair(op::makefolder("a/b"), answer::did(true)),
              std::make_pair(op::tryentries("a//b"),
                             answer::names(List<std::string>::cons(
                                 "c", List<std::string>::nil()))),
              std::make_pair(op::write_(".", ""), answer::did(false)),
              std::make_pair(op::write_("c", "some bytes"), answer::did(false)),
              std::make_pair(op::read_("a/c"), answer::did(false)),
              std::make_pair(op::makefolder("../home"), answer::did(true)),
              std::make_pair(op::trywrite("../b/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryread("a/.b"), answer::text("some bytes")),
              std::make_pair(op::makefolder("a/../a/b"), answer::did(true)),
              std::make_pair(op::tryrel("a/b/../c"), answer::text("a/c")),
              std::make_pair(op::tryremove("a/.b"), answer::did(true)),
              std::make_pair(op::makefolder("a"), answer::did(true)),
              std::make_pair(op::abs("../home/a/b"),
                             answer::text("@/home/../home/a/b")),
              std::make_pair(op::tryremove("a/b/c"), answer::did(true)),
              std::make_pair(op::write_("a/b/c", ""), answer::did(true)),
              std::make_pair(op::isfolder("a//b"), answer::did(true)),
              std::make_pair(op::tryread("../b/c"), answer::nothing()),
              std::make_pair(op::makefolder("a/../a/b"), answer::did(true)),
              std::make_pair(op::rename_("a/c", "a/.b"), answer::did(true)),
              std::make_pair(op::entries("../home/a/b"),
                             answer::names(List<std::string>::cons(
                                 "c", List<std::string>::nil()))),
              std::make_pair(op::makefolder("a/./b"), answer::did(true)),
              std::make_pair(op::copy_("a/", "b"), answer::did(false)),
              std::make_pair(op::append_("a", ""), answer::did(false))}),
          List<std::pair<op, answer>>::of({
              std::make_pair(op::tryread("../home/a/b"), answer::nothing()),
              std::make_pair(op::tryread("b/a"), answer::nothing()),
              std::make_pair(op::canon("a"), answer::text("")),
              std::make_pair(op::tryremove("b/a"), answer::did(false)),
              std::make_pair(op::copy_("a/b/c", "c"), answer::did(false)),
              std::make_pair(op::remove_("a/../b"), answer::did(false)),
              std::make_pair(op::trycanon("b"), answer::nothing()),
              std::make_pair(op::canon("a/c"), answer::text("")),
              std::make_pair(op::new_("b"), answer::did(true)),
              std::make_pair(op::tryentries("a/.b"), answer::nothing()),
              std::make_pair(op::tryappend("a/./b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::entries("a/../a/b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::rename_("b/a", "a/c"), answer::did(false)),
              std::make_pair(op::tryabs("../b/c"),
                             answer::text("@/home/../b/c")),
              std::make_pair(op::tryread("c"), answer::nothing()),
              std::make_pair(op::tryremove("b/a"), answer::did(false)),
              std::make_pair(op::exists_("b/a"), answer::did(false)),
              std::make_pair(op::copy_("a/b/c", ""), answer::did(false)),
              std::make_pair(op::removefolder("a"), answer::did(true)),
              std::make_pair(op::entries("a/b/"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::isfolder("a/c"), answer::did(false)),
              std::make_pair(op::tryread("a/../b"), answer::nothing()),
              std::make_pair(op::tryappend("a/b/..", "x"), answer::did(false)),
              std::make_pair(op::rename_("c", "a/c"), answer::did(false)),
              std::make_pair(op::tryread("c"), answer::nothing()),
              std::make_pair(op::copy_("a", "a/b/c"), answer::did(false)),
              std::make_pair(op::makefolder("a/b/c"), answer::did(true)),
              std::make_pair(op::tryappend("../b/", ""), answer::did(false)),
              std::make_pair(op::tryremove("b/a"), answer::did(false)),
              std::make_pair(op::write_("a/./b", "x"), answer::did(false)),
              std::make_pair(op::rename_("./a", "a/c"), answer::did(false)),
              std::make_pair(op::tryappend("c", "x"), answer::did(true)),
              std::make_pair(op::trycanon(".."), answer::text("@")),
              std::make_pair(op::tryremove("b/c"), answer::did(false)),
              std::make_pair(op::entries("a/b"),
                             answer::names(List<std::string>::cons(
                                 "c", List<std::string>::nil()))),
              std::make_pair(op::makefolder("./a"), answer::did(true)),
              std::make_pair(op::new_("a/"), answer::did(false)),
              std::make_pair(op::copy_("a/b/..", "a/c"), answer::did(false)),
              std::make_pair(op::write_("../home/a/b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::canon("a"), answer::text("@/home/a")),
              std::make_pair(op::rel("a/b/c"), answer::text("a/b/c")),
              std::make_pair(op::append_("..", "x"), answer::did(false)),
              std::make_pair(op::tryentries("a//b"),
                             answer::names(List<std::string>::cons(
                                 "c", List<std::string>::nil()))),
              std::make_pair(op::makefolder("b/a"), answer::did(false)),
              std::make_pair(op::rename_("a", "b/c"), answer::did(false)),
              std::make_pair(op::entries(".."),
                             answer::names(List<std::string>::cons(
                                 "home", List<std::string>::nil()))),
              std::make_pair(op::isfolder("a/"), answer::did(true)),
              std::make_pair(op::canon(".."), answer::text("@")),
              std::make_pair(op::trycanon("a"), answer::text("@/home/a")),
              std::make_pair(op::trywrite("a/c", ""), answer::did(true)),
              std::make_pair(op::tryappend("a/b/c", "x"), answer::did(false)),
              std::make_pair(op::remove_("b"), answer::did(false)),
              std::make_pair(op::makefolder("a/b"), answer::did(true)),
              std::make_pair(op::rel("a/b"), answer::text("a/b")),
              std::make_pair(op::rename_("a/c", "../home/a/b"),
                             answer::did(false)),
              std::make_pair(op::remove_("c/../c"), answer::did(false)),
              std::make_pair(op::removefolder("../a"), answer::did(true)),
              std::make_pair(op::tryread("a/.b"), answer::nothing()),
              std::make_pair(op::isfolder("a"), answer::did(true)),
              std::make_pair(op::isfolder("a/c"), answer::did(false)),
              std::make_pair(op::write_("../home", "x"), answer::did(false)),
              std::make_pair(op::abs("a/b/c"), answer::text("@/home/a/b/c")),
              std::make_pair(op::tryread("b"), answer::nothing()),
              std::make_pair(op::makefolder("c"), answer::did(false)),
              std::make_pair(op::read_("../b/"), answer::did(false)),
              std::make_pair(op::rename_("c", "a"), answer::did(false)),
              std::make_pair(op::rename_("../b/c", "c"), answer::did(false)),
              std::make_pair(op::tryabs("../b/"), answer::text("@/home/../b/")),
              std::make_pair(op::makefolder("../a"), answer::did(true)),
              std::make_pair(op::makefolder("b/c"), answer::did(true)),
              std::make_pair(op::tryremove("a/c"), answer::did(true)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::remove_("c/../c"), answer::did(false)),
              std::make_pair(op::tryappend("../home/a/b", "x"),
                             answer::did(false)),
              std::make_pair(op::tryappend("../home", "x"), answer::did(false)),
              std::make_pair(op::makefolder("b"), answer::did(true)),
              std::make_pair(op::size("b"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::trywrite("b", ""), answer::did(false)),
              std::make_pair(op::makefolder("a/."), answer::did(true)),
              std::make_pair(op::isfolder("a/.b"), answer::did(false)),
              std::make_pair(op::rel("a"), answer::text("a")),
              std::make_pair(op::isfolder("b/c"), answer::did(true)),
              std::make_pair(op::write_("a/b", ""), answer::did(false)),
              std::make_pair(op::write_("c/../c", ""), answer::did(false)),
              std::make_pair(op::read_("a/"), answer::did(false)),
              std::make_pair(op::trywrite("b", "x"), answer::did(false)),
              std::make_pair(op::tryrel("a/b/../c"), answer::text("a/c")),
              std::make_pair(op::append_("", "some bytes"), answer::did(false)),
              std::make_pair(op::tryremove("a/.b"), answer::did(false)),
              std::make_pair(op::open_("b"), answer::did(false)),
              std::make_pair(op::isfile("../home/a"), answer::did(false)),
              std::make_pair(op::entries("a"),
                             answer::names(List<std::string>::cons(
                                 "b", List<std::string>::nil()))),
              std::make_pair(op::rel("a/b"), answer::text("a/b")),
              std::make_pair(op::tryread("c"), answer::text("x")),
              std::make_pair(op::isfolder("b"), answer::did(true)),
              std::make_pair(op::trywrite("a//b", ""), answer::did(false)),
              std::make_pair(op::tryread("a/../a/b"), answer::nothing()),
              std::make_pair(op::tryrel("a/b/.."), answer::text("a")),
              std::make_pair(op::tryappend("a", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::trywrite("a/c", "x"), answer::did(true)),
              std::make_pair(op::tryabs("a"), answer::text("@/home/a")),
              std::make_pair(op::write_(".", ""), answer::did(false)),
              std::make_pair(op::makefolder("../b/c"), answer::did(true)),
              std::make_pair(op::tryread("c"), answer::text("x")),
              std::make_pair(
                  op::tryentries("./"),
                  answer::names(List<std::string>::of({"a", "b", "c"}))),
              std::make_pair(op::makefolder("../home/a"), answer::did(true)),
              std::make_pair(op::makefolder("a/b/.."), answer::did(true)),
              std::make_pair(op::isfile("../home/a/b"), answer::did(false)),
              std::make_pair(op::tryread("a/b/c"), answer::nothing()),
              std::make_pair(op::size("a/b/.."),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::makefolder("b"), answer::did(true)),
              std::make_pair(op::rename_("c", "a/../b"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryentries("a//b"),
                             answer::names(List<std::string>::cons(
                                 "c", List<std::string>::nil()))),
              std::make_pair(op::exists_(""), answer::did(false)),
              std::make_pair(op::open_("a/../b"), answer::did(false)),
              std::make_pair(op::trywrite("./a", ""), answer::did(false)),
              std::make_pair(op::tryremove("b/a"), answer::did(false)),
              std::make_pair(op::makefolder("../a"), answer::did(true)),
              std::make_pair(op::makefolder("a/.b"), answer::did(true)),
              std::make_pair(op::canon("a/b"), answer::text("@/home/a/b")),
              std::make_pair(op::size("a/b"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(
                  op::entries("a/b/.."),
                  answer::names(List<std::string>::of({".b", "b", "c"}))),
              std::make_pair(op::tryread("..."), answer::nothing()),
              std::make_pair(op::read_("."), answer::did(false)),
              std::make_pair(op::write_("a/b/..", ""), answer::did(false)),
              std::make_pair(op::abs("a/b/c"), answer::text("@/home/a/b/c")),
              std::make_pair(op::tryread("a/b/../c"), answer::text("x")),
              std::make_pair(op::tryread("../home/a/b"), answer::nothing()),
              std::make_pair(op::makefolder("a"), answer::did(true)),
              std::make_pair(op::isfolder("../home/a"), answer::did(true)),
              std::make_pair(op::tryread("a/b"), answer::nothing()),
              std::make_pair(op::isfile("c"), answer::did(true)),
              std::make_pair(op::read_("a"), answer::did(false)),
              std::make_pair(op::rename_("...", "b"), answer::did(false)),
              std::make_pair(op::tryread("a/c"), answer::text("x")),
              std::make_pair(op::tryread("a/"), answer::nothing()),
              std::make_pair(op::tryread("c/../c"), answer::nothing()),
              std::make_pair(op::rel("../home/a/b"), answer::text("a/b")),
              std::make_pair(op::rename_("a/../b", "./a"), answer::did(false)),
              std::make_pair(op::tryremove("b"), answer::did(false)),
              std::make_pair(op::remove_("a/b"), answer::did(true)),
              std::make_pair(op::makefolder("a/.b"), answer::did(true)),
              std::make_pair(op::tryread("a/b"), answer::nothing()),
              std::make_pair(op::tryread("a/./b"), answer::nothing()),
              std::make_pair(op::tryrel("a/./b"), answer::text("a/b")),
              std::make_pair(op::size("a"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::trycanon("a/."), answer::text("@/home/a")),
              std::make_pair(op::entries("a/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(
                  op::entries("a"),
                  answer::names(List<std::string>::of({".b", "b", "c"}))),
              std::make_pair(op::tryremove("a/b"), answer::did(false)),
              std::make_pair(op::append_("b/c", "some bytes"),
                             answer::did(false))}),
          List<std::pair<op, answer>>::of({
              std::make_pair(op::entries("..."),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::remove_("a/b/c"), answer::did(false)),
              std::make_pair(op::trywrite("b/a", "x"), answer::did(false)),
              std::make_pair(op::trywrite("a/b", ""), answer::did(false)),
              std::make_pair(op::remove_("b/a"), answer::did(false)),
              std::make_pair(op::exists_("."), answer::did(true)),
              std::make_pair(op::entries("../home/a"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::canon("b"), answer::text("")),
              std::make_pair(op::trycanon("a/b"), answer::nothing()),
              std::make_pair(op::rename_("c", "c"), answer::did(false)),
              std::make_pair(op::tryremove("a/b/c"), answer::did(false)),
              std::make_pair(op::tryread("c"), answer::nothing()),
              std::make_pair(op::makefolder("."), answer::did(true)),
              std::make_pair(op::rename_("a/b", "a/../b"), answer::did(false)),
              std::make_pair(op::tryabs("..."), answer::text("@/home/...")),
              std::make_pair(op::tryappend("b/a", "x"), answer::did(false)),
              std::make_pair(op::tryread("..."), answer::nothing()),
              std::make_pair(op::tryentries("b"), answer::nothing()),
              std::make_pair(op::isfolder("b"), answer::did(false)),
              std::make_pair(op::append_("a/b/..", "x"), answer::did(false)),
              std::make_pair(op::tryentries("a/.b"), answer::nothing()),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::trywrite("b/c", "x"), answer::did(false)),
              std::make_pair(op::size(""),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::rel("../home/a"), answer::text("a")),
              std::make_pair(op::tryrel("./"), answer::text(".")),
              std::make_pair(op::removefolder("../home/a"), answer::did(true)),
              std::make_pair(op::makefolder("../home/a"), answer::did(true)),
              std::make_pair(op::canon("b/c"), answer::text("")),
              std::make_pair(op::trywrite("a/b", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::makefolder("./"), answer::did(true)),
              std::make_pair(op::read_("./a"), answer::did(false)),
              std::make_pair(op::trywrite("b", ""), answer::did(true)),
              std::make_pair(op::write_("a/b", "x"), answer::did(true)),
              std::make_pair(op::tryentries("a/../a/b"), answer::nothing()),
              std::make_pair(op::tryread("b"), answer::text("")),
              std::make_pair(op::isfolder("a/b"), answer::did(false)),
              std::make_pair(op::new_("a/b/../c"), answer::did(false)),
              std::make_pair(op::makefolder("a/c"), answer::did(true)),
              std::make_pair(op::tryremove("..."), answer::did(false)),
              std::make_pair(op::size("a/."),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::rename_("a", "c/../c"), answer::did(false)),
              std::make_pair(op::isfile("c"), answer::did(false)),
              std::make_pair(op::tryremove("a/.b"), answer::did(false)),
              std::make_pair(op::append_(".", "x"), answer::did(false)),
              std::make_pair(op::exists_("a/c"), answer::did(true)),
              std::make_pair(op::makefolder("a/../b"), answer::did(false)),
              std::make_pair(op::trywrite("b/a", ""), answer::did(false)),
              std::make_pair(op::rename_("a/./b", "a/b/../c"),
                             answer::did(false)),
              std::make_pair(op::rename_("a/c", "a/../a/b"),
                             answer::did(false)),
              std::make_pair(op::makefolder("b/a"), answer::did(false)),
              std::make_pair(op::new_("c"), answer::did(true)),
              std::make_pair(op::open_(".."), answer::did(false)),
              std::make_pair(op::new_("b"), answer::did(false)),
              std::make_pair(op::tryremove("a//b"), answer::did(true)),
              std::make_pair(op::read_("a/c"), answer::did(false)),
              std::make_pair(op::rel("a/.b"), answer::text("a/.b")),
              std::make_pair(op::copy_("...", "c/../c"), answer::did(false)),
              std::make_pair(op::remove_("a/b/c"), answer::did(false)),
              std::make_pair(op::tryappend("a/", ""), answer::did(false)),
              std::make_pair(op::tryread("b/a"), answer::nothing()),
              std::make_pair(op::tryappend("a/b", "x"), answer::did(true)),
              std::make_pair(op::makefolder(""), answer::did(false)),
              std::make_pair(op::tryread("a/.b"), answer::nothing()),
              std::make_pair(op::tryread("a/b"), answer::text("x")),
              std::make_pair(op::makefolder("b"), answer::did(false)),
              std::make_pair(op::tryread("a/b"), answer::text("x")),
              std::make_pair(op::isfile("a/.b"), answer::did(false)),
              std::make_pair(op::tryappend("c", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::append_("a/.", "x"), answer::did(false)),
              std::make_pair(op::rename_("a/../a/b", "../b/c"),
                             answer::did(false)),
              std::make_pair(op::tryread("b"), answer::text("")),
              std::make_pair(op::read_("a"), answer::did(false)),
              std::make_pair(op::tryabs("a/b/"), answer::text("@/home/a/b/")),
              std::make_pair(op::tryread("../b/c"), answer::nothing()),
              std::make_pair(op::makefolder("../home"), answer::did(true)),
              std::make_pair(op::makefolder("b/a"), answer::did(false)),
              std::make_pair(op::trywrite("a/./b", "x"), answer::did(true)),
              std::make_pair(op::tryread("a/.b"), answer::nothing()),
              std::make_pair(op::tryabs("b"), answer::text("@/home/b")),
              std::make_pair(op::rename_("../home/a/b", "a/b/c"),
                             answer::did(false)),
              std::make_pair(op::tryremove("a/../b"), answer::did(true)),
              std::make_pair(op::append_("b", "x"), answer::did(true)),
              std::make_pair(op::tryread("a/b"), answer::text("x")),
              std::make_pair(op::exists_("./a"), answer::did(true)),
              std::make_pair(op::abs("../home/a/b"),
                             answer::text("@/home/../home/a/b")),
              std::make_pair(op::tryremove("../a"), answer::did(false)),
              std::make_pair(op::isfolder(""), answer::did(false)),
              std::make_pair(op::exists_("."), answer::did(true)),
              std::make_pair(op::append_("../home/a", ""), answer::did(false)),
              std::make_pair(op::entries("./a"),
                             answer::names(List<std::string>::cons(
                                 "b", List<std::string>::cons(
                                          "c", List<std::string>::nil())))),
              std::make_pair(op::trycanon("a/b"), answer::text("@/home/a/b")),
              std::make_pair(op::canon("b/a"), answer::text("")),
              std::make_pair(op::append_("a/c", ""), answer::did(false)),
              std::make_pair(op::open_("a/.b"), answer::did(true)),
              std::make_pair(op::isfile("a/b/c"), answer::did(false)),
              std::make_pair(op::remove_("b"), answer::did(false)),
              std::make_pair(op::tryabs("a/b/c"), answer::text("@/home/a/b/c")),
              std::make_pair(op::trywrite("c", "x"), answer::did(true)),
              std::make_pair(op::isfile("a/b/c"), answer::did(false)),
              std::make_pair(op::tryabs("a/b/c"), answer::text("@/home/a/b/c")),
              std::make_pair(op::rename_("a/b/../c", "b"), answer::did(false)),
              std::make_pair(op::tryappend("b/a", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::open_("a/"), answer::did(false)),
              std::make_pair(op::tryrel("../home/a/b"), answer::text("a/b")),
              std::make_pair(
                  op::entries("a"),
                  answer::names(List<std::string>::of({".b", "b", "c"}))),
              std::make_pair(op::size("b/a"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::tryrel("a/../b"), answer::text("b")),
              std::make_pair(op::tryentries("a/b/.."), answer::nothing()),
              std::make_pair(op::tryabs("b"), answer::text("@/home/b")),
              std::make_pair(op::tryappend("../home/a/b", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::write_("a/c", "x"), answer::did(false)),
              std::make_pair(op::tryabs("../home/a"),
                             answer::text("@/home/../home/a")),
              std::make_pair(op::rename_("a/c", "b/a"), answer::did(false)),
              std::make_pair(op::tryentries("b/c"), answer::nothing()),
              std::make_pair(op::entries("../a"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("a/"), answer::did(true)),
              std::make_pair(op::removefolder("a/.b"), answer::did(true)),
              std::make_pair(op::makefolder(".."), answer::did(true)),
              std::make_pair(op::tryentries("c"), answer::nothing()),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::remove_("a/../b"), answer::did(false)),
              std::make_pair(op::rename_("a/c", "a//b"), answer::did(false)),
              std::make_pair(op::read_("b"), answer::did(false)),
              std::make_pair(op::tryrel("c"), answer::text("c")),
              std::make_pair(op::tryappend(".", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::open_("a/b/"), answer::did(false)),
              std::make_pair(op::tryentries(".."),
                             answer::names(List<std::string>::cons(
                                 "home", List<std::string>::nil()))),
              std::make_pair(op::remove_("../home/a"), answer::did(true)),
              std::make_pair(op::rel("./"), answer::text(".")),
              std::make_pair(op::canon("a/c"), answer::text("@/home/a/c")),
              std::make_pair(op::tryremove("a/./b"), answer::did(true)),
              std::make_pair(op::tryread("./a"), answer::nothing()),
              std::make_pair(op::rel("a/c"), answer::text("a/c")),
              std::make_pair(op::append_("a", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::trywrite("c/../c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::trycanon(".."), answer::text("@")),
              std::make_pair(op::tryread("a/b/c"), answer::nothing())}),
          List<std::pair<op, answer>>::of({
              std::make_pair(op::rename_("a/c", "a/c"), answer::did(false)),
              std::make_pair(op::rel("a"), answer::text("a")),
              std::make_pair(op::rename_("b/c", "b"), answer::did(false)),
              std::make_pair(op::tryentries("b/a"), answer::nothing()),
              std::make_pair(op::trywrite("a/b/c", "x"), answer::did(false)),
              std::make_pair(op::tryappend("a/../a/b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryappend("a/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::trycanon("b/a"), answer::nothing()),
              std::make_pair(op::rel(".."), answer::text("..")),
              std::make_pair(op::read_("../home/a/b"), answer::did(false)),
              std::make_pair(op::tryread("../b/c"), answer::nothing()),
              std::make_pair(op::append_("a/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryentries("../b/c"), answer::nothing()),
              std::make_pair(op::trywrite("a/", "x"), answer::did(false)),
              std::make_pair(op::write_(".", "x"), answer::did(false)),
              std::make_pair(op::copy_("b/a", "./a"), answer::did(false)),
              std::make_pair(op::new_("a/.b"), answer::did(false)),
              std::make_pair(op::tryappend("b/c", "x"), answer::did(false)),
              std::make_pair(op::abs("a/../b"), answer::text("@/home/a/../b")),
              std::make_pair(op::tryread("../b/"), answer::nothing()),
              std::make_pair(op::entries("./"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryentries("b/c"), answer::nothing()),
              std::make_pair(op::rename_("b/c", "a/b"), answer::did(false)),
              std::make_pair(op::isfolder("a/../b"), answer::did(false)),
              std::make_pair(op::write_("b/a", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::trywrite("../home", "x"), answer::did(false)),
              std::make_pair(op::exists_("../home"), answer::did(true)),
              std::make_pair(op::trycanon("a"), answer::nothing()),
              std::make_pair(op::size("a"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::tryappend("a/b/c", "x"), answer::did(false)),
              std::make_pair(op::tryabs("a/b/c"), answer::text("@/home/a/b/c")),
              std::make_pair(op::append_("a", "x"), answer::did(true)),
              std::make_pair(op::append_("a//b", ""), answer::did(false)),
              std::make_pair(op::rel(".."), answer::text("..")),
              std::make_pair(op::rel("b"), answer::text("b")),
              std::make_pair(op::write_("a/b/c", ""), answer::did(false)),
              std::make_pair(op::exists_("a/c"), answer::did(false)),
              std::make_pair(op::makefolder(".."), answer::did(true)),
              std::make_pair(op::makefolder("./a"), answer::did(false)),
              std::make_pair(op::makefolder("b"), answer::did(true)),
              std::make_pair(op::tryappend("./", ""), answer::did(false)),
              std::make_pair(op::append_("../a", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::tryappend("../home/a/b", "x"),
                             answer::did(false)),
              std::make_pair(op::tryread("a/b/"), answer::nothing()),
              std::make_pair(op::append_("../home/a", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::rel("../home/a"), answer::text("a")),
              std::make_pair(op::makefolder("a/."), answer::did(false)),
              std::make_pair(op::write_("a", ""), answer::did(true)),
              std::make_pair(op::makefolder("../home/a"), answer::did(false)),
              std::make_pair(op::write_("a/b/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryappend("a/./b", ""), answer::did(false)),
              std::make_pair(op::entries("a/b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryappend("a/c", "x"), answer::did(false)),
              std::make_pair(op::remove_("..."), answer::did(false)),
              std::make_pair(op::entries("a/../b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryabs("../home/a"),
                             answer::text("@/home/../home/a")),
              std::make_pair(op::tryread("a/b/../c"), answer::nothing()),
              std::make_pair(op::rel("b/c"), answer::text("b/c")),
              std::make_pair(op::open_("a/./b"), answer::did(false)),
              std::make_pair(op::write_("b/c", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::rename_("c", "../a"), answer::did(false)),
              std::make_pair(op::read_("a/../b"), answer::did(false)),
              std::make_pair(op::makefolder("a/b/c"), answer::did(false)),
              std::make_pair(op::makefolder("a/../a/b"), answer::did(false)),
              std::make_pair(op::append_("../home/a/b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryremove("a/b/c"), answer::did(false)),
              std::make_pair(op::tryread("./"), answer::nothing()),
              std::make_pair(op::abs("a/b/.."), answer::text("@/home/a/b/..")),
              std::make_pair(op::exists_("a/../b"), answer::did(false)),
              std::make_pair(op::isfile("..."), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryread(".."), answer::nothing()),
              std::make_pair(op::makefolder("a/b/c"), answer::did(false)),
              std::make_pair(op::makefolder("a/."), answer::did(false)),
              std::make_pair(op::append_("b/c", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::tryread("a/../b"), answer::nothing()),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::read_("a/b"), answer::did(false)),
              std::make_pair(op::copy_("a", "..."), answer::did(true)),
              std::make_pair(op::write_("a/b", "x"), answer::did(false)),
              std::make_pair(op::makefolder(""), answer::did(false)),
              std::make_pair(op::exists_("a/b/c"), answer::did(false)),
              std::make_pair(op::trywrite("a/./b", ""), answer::did(false)),
              std::make_pair(op::makefolder("a/c"), answer::did(false)),
              std::make_pair(op::append_("../b/", "x"), answer::did(false)),
              std::make_pair(op::open_("a//b"), answer::did(false)),
              std::make_pair(op::tryread("c/../c"), answer::nothing()),
              std::make_pair(op::open_("a/./b"), answer::did(false)),
              std::make_pair(op::tryrel("c"), answer::text("c")),
              std::make_pair(op::size("a//b"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::tryappend("a/b/", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryabs("b/a"), answer::text("@/home/b/a")),
              std::make_pair(op::read_(""), answer::did(false)), std::make_pair(
                                                                     op::entries(
                                                                         "b/a"),
                                                                     answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("a/b"), answer::did(false)),
              std::make_pair(op::trywrite("../home/a/b", "x"),
                             answer::did(false)),
              std::make_pair(op::trywrite("a//b", ""), answer::did(false)),
              std::make_pair(op::size("c"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::tryabs("a/c"), answer::text("@/home/a/c")),
              std::make_pair(op::tryread(".."), answer::nothing()),
              std::make_pair(op::exists_("..."), answer::did(true)),
              std::make_pair(op::tryread("."), answer::nothing()),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::write_("a/../a/b", "x"), answer::did(false)),
              std::make_pair(op::isfolder("a/b/"), answer::did(false)),
              std::make_pair(op::abs("a/."), answer::text("@/home/a/.")),
              std::make_pair(op::tryappend("a/", "x"), answer::did(false)),
              std::make_pair(op::entries("a"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::rel("c"), answer::text("c")),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::tryappend("a/b/../c", "x"),
                             answer::did(false)),
              std::make_pair(op::entries("a/b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::new_(".."), answer::did(false)),
              std::make_pair(op::new_("c"), answer::did(true)),
              std::make_pair(op::rename_("b/a", "a"), answer::did(false)),
              std::make_pair(op::makefolder("..."), answer::did(false)),
              std::make_pair(op::canon("a/c"), answer::text("")),
              std::make_pair(op::abs("a/./b"), answer::text("@/home/a/./b")),
              std::make_pair(op::canon("a/c"), answer::text("")),
              std::make_pair(op::tryentries("a/."), answer::nothing()),
              std::make_pair(op::write_("a", ""), answer::did(true)),
              std::make_pair(op::remove_("../home/a"), answer::did(false)),
              std::make_pair(op::isfile("./"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::rel(".."), answer::text("..")),
              std::make_pair(op::tryremove("a//b"), answer::did(false)),
              std::make_pair(op::makefolder("b"), answer::did(true)),
              std::make_pair(op::open_("a/b/c"), answer::did(false)),
              std::make_pair(op::copy_("a/b/..", "a/"), answer::did(false)),
              std::make_pair(op::new_("../home/a/b"), answer::did(false)),
              std::make_pair(op::write_("b", ""), answer::did(false)),
              std::make_pair(op::size("a/../a/b"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::write_("../a", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::abs("b/a"), answer::text("@/home/b/a"))}),
          List<std::pair<op, answer>>::of({
              std::make_pair(op::tryappend("a//b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryappend("a/b/", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::exists_("a/b/c"), answer::did(false)),
              std::make_pair(op::remove_("a/b/../c"), answer::did(false)),
              std::make_pair(op::makefolder("../home/a"), answer::did(true)),
              std::make_pair(op::trywrite("b", ""), answer::did(true)),
              std::make_pair(op::rel("a/b"), answer::text("a/b")),
              std::make_pair(op::isfolder("c"), answer::did(false)),
              std::make_pair(op::tryabs("b/a"), answer::text("@/home/b/a")),
              std::make_pair(op::trycanon("c"), answer::nothing()),
              std::make_pair(op::write_("b/c", ""), answer::did(false)),
              std::make_pair(op::write_("a//b", "x"), answer::did(true)),
              std::make_pair(op::write_("c", "some bytes"), answer::did(true)),
              std::make_pair(op::isfolder("../b/c"), answer::did(false)),
              std::make_pair(op::isfile("c/../c"), answer::did(false)),
              std::make_pair(op::write_("..", "x"), answer::did(false)),
              std::make_pair(op::entries("../b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("../home/a"), answer::did(true)),
              std::make_pair(op::entries("a/../a/b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::trycanon("./"), answer::text("@/home")),
              std::make_pair(op::new_("a/b/"), answer::did(false)),
              std::make_pair(op::tryrel("a"), answer::text("a")),
              std::make_pair(op::tryrel("./"), answer::text(".")),
              std::make_pair(op::write_(".", ""), answer::did(false)),
              std::make_pair(op::new_("c"), answer::did(false)),
              std::make_pair(op::tryremove("a/c"), answer::did(false)),
              std::make_pair(op::rename_("a/c", "b/c"), answer::did(false)),
              std::make_pair(op::tryabs("a/b/../c"),
                             answer::text("@/home/a/b/../c")),
              std::make_pair(op::makefolder("a//b"), answer::did(false)),
              std::make_pair(op::open_("b"), answer::did(true)),
              std::make_pair(op::tryremove("a/b/../c"), answer::did(false)),
              std::make_pair(op::read_("b/c"), answer::did(false)),
              std::make_pair(op::open_("a/.b"), answer::did(true)),
              std::make_pair(op::makefolder("../home/a/b"), answer::did(false)),
              std::make_pair(op::rename_("b/a", "a/b/../c"),
                             answer::did(false)),
              std::make_pair(op::trywrite("a/", ""), answer::did(false)),
              std::make_pair(op::canon("a/"), answer::text("@/home/a")),
              std::make_pair(op::entries("b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::removefolder("a/../a/b"), answer::did(true)),
              std::make_pair(op::rel("c"), answer::text("c")),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::isfile("../home"), answer::did(false)),
              std::make_pair(op::tryread(".."), answer::nothing()),
              std::make_pair(op::trycanon("a/b/c"), answer::nothing()),
              std::make_pair(op::abs("../a"), answer::text("@/home/../a")),
              std::make_pair(op::canon("../a"), answer::text("")),
              std::make_pair(op::isfolder("."), answer::did(true)),
              std::make_pair(op::write_("b/a", ""), answer::did(false)),
              std::make_pair(op::read_("b/c"), answer::did(false)),
              std::make_pair(op::write_("a/c", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::open_("a//b"), answer::did(true)),
              std::make_pair(op::tryread("a/b/.."), answer::nothing()),
              std::make_pair(op::read_("b"), answer::text("")),
              std::make_pair(op::rel("a/.b"), answer::text("a/.b")),
              std::make_pair(op::isfile("b/a"), answer::did(false)),
              std::make_pair(
                  op::entries("a/."),
                  answer::names(List<std::string>::of({".b", "b", "c"}))),
              std::make_pair(op::exists_("a/c"), answer::did(true)),
              std::make_pair(op::tryappend("b/c", "x"), answer::did(false)),
              std::make_pair(op::append_("a/.", ""), answer::did(false)),
              std::make_pair(op::open_("c"), answer::did(true)),
              std::make_pair(op::tryappend("a/./b", "x"), answer::did(true)),
              std::make_pair(op::remove_("..."), answer::did(false)),
              std::make_pair(op::makefolder("a/c"), answer::did(false)),
              std::make_pair(op::makefolder("b/c"), answer::did(false)),
              std::make_pair(op::rename_("a/b", "a/c"), answer::did(true)),
              std::make_pair(op::tryabs("a/c"), answer::text("@/home/a/c")),
              std::make_pair(op::write_("c", "some bytes"), answer::did(true)),
              std::make_pair(op::trywrite("", "x"), answer::did(false)),
              std::make_pair(op::read_("a//b"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::rel("../home"), answer::text(".")),
              std::make_pair(op::tryappend("a/b/../c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryremove("a/b"), answer::did(false)),
              std::make_pair(op::tryremove("a/b/c"), answer::did(false)),
              std::make_pair(op::makefolder("c/../c"), answer::did(false)),
              std::make_pair(op::trywrite("a", "x"), answer::did(false)),
              std::make_pair(op::rel("a/../b"), answer::text("b")),
              std::make_pair(op::tryremove("a/c"), answer::did(true)),
              std::make_pair(op::open_("a/c"), answer::did(true)),
              std::make_pair(op::trywrite("a/b", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::rename_("b", "c"), answer::did(true)),
              std::make_pair(op::tryremove("a//b"), answer::did(true)),
              std::make_pair(op::entries("../b/"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("../home"), answer::did(true)),
              std::make_pair(op::size("a//b"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::trywrite("a/b/", "x"), answer::did(false)),
              std::make_pair(op::size(".."),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::trywrite("a", "x"), answer::did(false)),
              std::make_pair(op::makefolder("../home"), answer::did(true)),
              std::make_pair(op::open_("a"), answer::did(false)),
              std::make_pair(op::makefolder("c"), answer::did(false)),
              std::make_pair(op::entries("../home/a/b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryrel("a/../a/b"), answer::text("a/b")),
              std::make_pair(op::write_("./", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::isfile("a//b"), answer::did(false)),
              std::make_pair(op::rel("a/c"), answer::text("a/c")),
              std::make_pair(op::rel("b"), answer::text("b")),
              std::make_pair(op::trywrite("../a", ""), answer::did(true)),
              std::make_pair(op::write_("a/b/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::rename_("a", "../b/c"), answer::did(false)),
              std::make_pair(op::tryappend("a/b/..", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::makefolder("c"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::write_("a/b/../c", "x"), answer::did(false)),
              std::make_pair(op::entries("a/b/.."),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("c"), answer::did(false)),
              std::make_pair(op::tryread("./"), answer::nothing()),
              std::make_pair(op::makefolder("a/b"), answer::did(true)),
              std::make_pair(op::isfile("a/"), answer::did(false)),
              std::make_pair(op::rel("./a"), answer::text("a")),
              std::make_pair(op::canon("a/../b"), answer::text("")),
              std::make_pair(op::rel("."), answer::text(".")),
              std::make_pair(op::rename_("b/c", "../b/c"), answer::did(false)),
              std::make_pair(op::isfolder("a/../a/b"), answer::did(true)),
              std::make_pair(op::tryappend("a/c", ""), answer::did(true)),
              std::make_pair(op::new_("a/b/c"), answer::did(true)),
              std::make_pair(op::trywrite("a/b/", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::isfolder("..."), answer::did(false)),
              std::make_pair(op::tryappend("a/.b", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::copy_("../b/", "a/b/"), answer::did(false)),
              std::make_pair(op::append_("a//b", "x"), answer::did(false)),
              std::make_pair(op::makefolder("c/../c"), answer::did(false)),
              std::make_pair(op::read_("c"), answer::text("")),
              std::make_pair(op::open_("../home/a/b"), answer::did(false)),
              std::make_pair(op::removefolder("a/b"), answer::did(true)),
              std::make_pair(op::tryappend("../home/a", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::rel("a/b"), answer::text("a/b")),
              std::make_pair(op::open_("a/../a/b"), answer::did(true)),
              std::make_pair(op::size("../b/"),
                             answer::number(std::optional<int64_t>())),
              std::make_pair(op::copy_("a/b", "a/."), answer::did(false)),
              std::make_pair(op::makefolder("a/../a/b"), answer::did(false)),
              std::make_pair(op::trywrite("a", ""), answer::did(false)),
              std::make_pair(op::tryappend("b/a", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::write_("a/../a/b", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::write_("b", "x"), answer::did(true)),
              std::make_pair(op::tryremove("..."), answer::did(false)),
              std::make_pair(op::append_("a//b", "x"), answer::did(true)),
              std::make_pair(op::entries("a/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("../home"), answer::did(true)),
              std::make_pair(op::tryread("./"), answer::nothing()),
              std::make_pair(op::read_("a/b/c"), answer::did(false))}),
          List<std::pair<op, answer>>::of({
              std::make_pair(op::removefolder("a"), answer::did(true)),
              std::make_pair(op::rename_("c", "a/.b"), answer::did(false)),
              std::make_pair(op::rename_("...", "b/a"), answer::did(false)),
              std::make_pair(op::rename_("a/c", "./a"), answer::did(false)),
              std::make_pair(op::isfile("a/b/../c"), answer::did(false)),
              std::make_pair(op::tryabs("../b/"), answer::text("@/home/../b/")),
              std::make_pair(op::makefolder("c"), answer::did(true)),
              std::make_pair(op::entries("../home/a/b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::write_("../a", "some bytes"),
                             answer::did(true)),
              std::make_pair(op::isfile("a/./b"), answer::did(false)),
              std::make_pair(op::exists_("a//b"), answer::did(false)),
              std::make_pair(op::tryappend("c", "x"), answer::did(false)),
              std::make_pair(op::open_("b/a"), answer::did(false)),
              std::make_pair(op::write_("a", "some bytes"), answer::did(true)),
              std::make_pair(op::write_("a/c", "x"), answer::did(false)),
              std::make_pair(op::makefolder("../b/c"), answer::did(true)),
              std::make_pair(op::copy_("a/b", "../home/a"), answer::did(false)),
              std::make_pair(op::isfolder("a/../b"), answer::did(false)),
              std::make_pair(op::new_(".."), answer::did(false)),
              std::make_pair(op::rename_("a/b/../c", "b/c"),
                             answer::did(false)),
              std::make_pair(op::append_("b/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::canon("../b/c"), answer::text("@/b/c")),
              std::make_pair(op::rel("."), answer::text(".")), std::make_pair(
                                                                   op::rename_(
                                                                       "../home/a/b",
                                                                       "a/.b"),
                                                                   answer::did(
                                                                       false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::read_("a/b/c"), answer::did(false)),
              std::make_pair(op::copy_("", "b/c"), answer::did(false)),
              std::make_pair(op::exists_("a/"), answer::did(false)),
              std::make_pair(op::rel("../b/c"), answer::text("../b/c")),
              std::make_pair(op::remove_("a/b/c"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(op::canon("a/b/c"), answer::text("")),
              std::make_pair(op::makefolder("a"), answer::did(false)),
              std::make_pair(op::rel("c"), answer::text("c")),
              std::make_pair(op::tryappend("c", ""), answer::did(false)),
              std::make_pair(op::isfolder("a/b/c"), answer::did(false)),
              std::make_pair(op::trycanon("b/a"), answer::nothing()),
              std::make_pair(op::rename_("c", "c"), answer::did(true)),
              std::make_pair(op::write_("a/.", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::trycanon("../b/"), answer::text("@/b")),
              std::make_pair(op::abs("a/b/../c"),
                             answer::text("@/home/a/b/../c")),
              std::make_pair(op::read_("a"), answer::text("some bytes")),
              std::make_pair(op::new_("a/c"), answer::did(false)),
              std::make_pair(op::tryremove("a/c"), answer::did(false)),
              std::make_pair(op::tryread("c"), answer::nothing()),
              std::make_pair(op::new_("c"), answer::did(false)),
              std::make_pair(op::abs("./a"), answer::text("@/home/./a")),
              std::make_pair(op::exists_("a/.b"), answer::did(false)),
              std::make_pair(op::rename_("a/b", "a/b/c"), answer::did(false)),
              std::make_pair(op::write_("c", "x"), answer::did(false)),
              std::make_pair(op::entries("a/../a/b"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryread("b/a"), answer::nothing()),
              std::make_pair(op::copy_("a", "a/"), answer::did(false)),
              std::make_pair(op::read_("b/c"), answer::did(false)),
              std::make_pair(op::remove_("a/b"), answer::did(false)),
              std::make_pair(op::entries("c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::abs("../b/"), answer::text("@/home/../b/")),
              std::make_pair(op::rename_("a/c", "b/a"), answer::did(false)),
              std::make_pair(op::append_("..", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::remove_("b/a"), answer::did(false)),
              std::make_pair(op::makefolder("."), answer::did(true)),
              std::make_pair(op::trywrite("c/../c", "x"), answer::did(false)),
              std::make_pair(op::read_("a/../b"), answer::did(false)),
              std::make_pair(op::trywrite("b", ""), answer::did(true)),
              std::make_pair(op::tryabs("a/./b"), answer::text("@/home/a/./b")),
              std::make_pair(op::isfile("b/a"), answer::did(false)),
              std::make_pair(op::tryappend("..", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::tryentries("a/b/"), answer::nothing()),
              std::make_pair(op::tryabs("b/c"), answer::text("@/home/b/c")),
              std::make_pair(op::tryread("./a"), answer::text("some bytes")),
              std::make_pair(op::tryentries("../home/a/b"), answer::nothing()),
              std::make_pair(op::write_("a/../b", "x"), answer::did(false)),
              std::make_pair(op::tryread("a/../b"), answer::nothing()),
              std::make_pair(op::append_("a/./b", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::abs("a/b"), answer::text("@/home/a/b")),
              std::make_pair(op::trywrite("./a", ""), answer::did(true)),
              std::make_pair(op::rel("../home"), answer::text(".")),
              std::make_pair(op::tryremove("a/b/c"), answer::did(false)),
              std::make_pair(op::entries("a/b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::makefolder("a"), answer::did(false)),
              std::make_pair(op::tryrel("./a"), answer::text("a")),
              std::make_pair(op::write_("../home/a/b", "x"),
                             answer::did(false)),
              std::make_pair(op::rel("b"), answer::text("b")),
              std::make_pair(op::tryrel("../home"), answer::text(".")),
              std::make_pair(op::tryappend("b/c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::entries("../home/a"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::read_("../a"), answer::text("some bytes")),
              std::make_pair(op::trycanon("a/c"), answer::nothing()),
              std::make_pair(op::makefolder("../b/c"), answer::did(true)),
              std::make_pair(op::makefolder("a/b/.."), answer::did(false)),
              std::make_pair(op::makefolder("."), answer::did(true)),
              std::make_pair(op::write_("c", ""), answer::did(false)),
              std::make_pair(op::write_("b/c", "x"), answer::did(false)),
              std::make_pair(op::write_("./", "x"), answer::did(false)),
              std::make_pair(op::tryread("c"), answer::nothing()),
              std::make_pair(op::new_("a/b/c"), answer::did(false)),
              std::make_pair(op::write_("a/../a/b", "some bytes"),
                             answer::did(false)),
              std::make_pair(
                  op::entries(".."),
                  answer::names(List<std::string>::of({"a", "b", "home"}))),
              std::make_pair(op::makefolder("../home"), answer::did(true)),
              std::make_pair(op::append_("", "x"), answer::did(false)),
              std::make_pair(op::tryremove("a/c"), answer::did(false)),
              std::make_pair(op::rename_("b/a", "a/b"), answer::did(false)),
              std::make_pair(op::makefolder("a/b/../c"), answer::did(false)),
              std::make_pair(op::isfolder("b/a"), answer::did(false)),
              std::make_pair(op::tryremove("c"), answer::did(true)),
              std::make_pair(op::rename_("a/c", "b/a"), answer::did(false)),
              std::make_pair(op::canon("../home"), answer::text("@/home")),
              std::make_pair(op::abs("../home"),
                             answer::text("@/home/../home")),
              std::make_pair(op::trywrite("../b/", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::entries("a/b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::tryentries("a/b/../c"), answer::nothing()),
              std::make_pair(op::trywrite("a/.b", ""), answer::did(false)),
              std::make_pair(op::trywrite("a/b/../c", "some bytes"),
                             answer::did(false)),
              std::make_pair(op::canon("a/c"), answer::text("")),
              std::make_pair(op::exists_("../a"), answer::did(true)),
              std::make_pair(op::write_("a/b/c", "x"), answer::did(false)),
              std::make_pair(op::canon("a/b"), answer::text("")),
              std::make_pair(op::rename_("a/b", "a/b/c"), answer::did(false)),
              std::make_pair(op::exists_("a//b"), answer::did(false)),
              std::make_pair(op::rename_("b/c", "c"), answer::did(false)),
              std::make_pair(op::makefolder("../home/a"), answer::did(false)),
              std::make_pair(op::makefolder("a/../a/b"), answer::did(false)),
              std::make_pair(op::open_("a/b"), answer::did(false)),
              std::make_pair(op::tryhere(), answer::text("@/home")),
              std::make_pair(
                  op::entries(".."),
                  answer::names(List<std::string>::of({"a", "b", "home"}))),
              std::make_pair(op::tryread(".."), answer::nothing()),
              std::make_pair(op::open_("a/b/"), answer::did(false)),
              std::make_pair(op::entries("../b/c"),
                             answer::names(List<std::string>::nil())),
              std::make_pair(op::read_(""), answer::did(false)),
              std::make_pair(op::makefolder(".."), answer::did(true)),
              std::make_pair(op::makefolder("../home/a/b"), answer::did(false)),
              std::make_pair(op::exists_("a/c"), answer::did(false)),
              std::make_pair(op::makefolder("b/c"), answer::did(false)),
              std::make_pair(op::new_("../home/a"), answer::did(false)),
              std::make_pair(op::tryread("a"), answer::text("")),
              std::make_pair(op::rel("b"), answer::text("b")),
              std::make_pair(op::makefolder("a/"), answer::did(false)),
              std::make_pair(op::write_("../home", "some bytes"),
                             answer::did(false))})});
  static std::optional<uint64_t>
  replay_from(const List<std::pair<op, answer>> &l, uint64_t n);
  /// Run the script numbered @p i, in an empty folder `DirModelTest::home` in
  /// one that has nothing else: the number of the first operation that answers
  /// otherwise than the model, if one does.
  static std::optional<uint64_t> replay(uint64_t i);
  static inline const uint64_t script_count = scripts.length();
};

struct Scripts {
  static std::optional<uint64_t> replay(uint64_t i);
  static inline const uint64_t script_count = DirModelTest::script_count;
};

template <typename A> A ListDef::nth(uint64_t n, const List<A> &l, A default_) {
  const List<A> *cur_l = &l;
  while (n != 0) {
    if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
      return default_;
    }
    const auto &[_, l_] = std::get<typename List<A>::Cons>(cur_l->v());
    cur_l = l_.get();
    --n;
  }
  if (std::holds_alternative<typename List<A>::Nil>(cur_l->v())) {
    return default_;
  }
  const auto &[x, _] = std::get<typename List<A>::Cons>(cur_l->v());
  return x;
}
