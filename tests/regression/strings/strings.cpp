#include "strings.h"

bool Str::is_empty(std::string_view s) {
  return static_cast<int64_t>(s.size()) == INT64_C(0);
}

std::optional<int64_t> Str::find(std::string_view t, std::string_view s) {
  int64_t i = static_cast<int64_t>(std::min(s.find(t, 0uz), s.size()));
  if (static_cast<int64_t>(
          (static_cast<uint64_t>(i) +
           static_cast<uint64_t>(static_cast<int64_t>(t.size()))) &
          UINT64_C(9223372036854775807)) <=
      static_cast<int64_t>(s.size())) {
    return std::make_optional<int64_t>(i);
  }
  return std::optional<int64_t>();
}

bool Str::contains(std::string_view t, std::string_view s) {
  auto _cs = find(t, s);
  return _cs.has_value();
}

std::string Str::trim_start(std::string_view s) {
  return std::string(s.substr(std::min(
      static_cast<std::size_t>(static_cast<int64_t>(std::min(
          s.find_first_not_of(std::string_view{spaces}, 0uz), s.size()))),
      s.size())));
}

std::string Str::trim_end(std::string_view s) {
  return std::string(
      s.substr(std::min(0uz, s.size()),
               static_cast<std::size_t>(static_cast<int64_t>(
                   s.find_last_not_of(std::string_view{spaces}) + 1)) -
               0uz));
}

std::string Str::trim(std::string_view s) {
  int64_t search_other1 = static_cast<int64_t>(
      std::min(s.find_first_not_of(std::string_view{spaces}, 0uz), s.size()));
  return std::string(
      s.substr(std::min(static_cast<std::size_t>(search_other1), s.size()),
               static_cast<std::size_t>(static_cast<int64_t>(
                   s.find_last_not_of(std::string_view{spaces}) + 1)) -
               static_cast<std::size_t>(search_other1)));
}

List<std::string> Str::split_from(std::string_view sep, std::string_view s,
                                  int64_t i) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<std::string>> _root{};
  std::shared_ptr<List<std::string>> *_write = nullptr;
  while (true) {
    int64_t j = static_cast<int64_t>(
        std::min(s.find(sep, static_cast<std::size_t>(i)), s.size()));
    if (j < static_cast<int64_t>(s.size())) {
      auto _cell = List<std::string>::Cons(
          std::string(s.substr(std::min(static_cast<std::size_t>(i), s.size()),
                               static_cast<std::size_t>(j) -
                               static_cast<std::size_t>(i))),
          nullptr);
      List<std::string> &_node =
          _write ? *(*_write =
                         std::make_shared<List<std::string>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<std::string>::Cons>(_node.v_mut()).l;
      i = static_cast<int64_t>(
          (static_cast<uint64_t>(j) +
           static_cast<uint64_t>(static_cast<int64_t>(sep.size()))) &
          UINT64_C(9223372036854775807));
    } else {
      auto _value = List<std::string>::cons(
          std::string(s.substr(std::min(static_cast<std::size_t>(i),
                                        s.size()))),
          List<std::string>::nil());
      (_write ? *(*_write =
                      std::make_shared<List<std::string>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
  }
  return std::move(*_root);
}

List<std::string> Str::split(std::string_view sep, const std::string &s) {
  return is_empty(sep) ? List<std::string>::cons(s, List<std::string>::nil())
                       : split_from(sep, std::string_view{s}, INT64_C(0));
}

std::optional<std::pair<std::string, std::string>>
Str::split_first(std::string_view sep, std::string_view s) {
  auto _cs = find(sep, s);
  if (_cs.has_value()) {
    const int64_t &i = *_cs;
    return std::make_optional<std::pair<std::string, std::string>>(std::make_pair(
        std::string(s.substr(std::min(0uz, s.size()),
                             static_cast<std::size_t>(i) - 0uz)),
        std::string(s.substr(std::min(
            static_cast<std::size_t>(static_cast<int64_t>(
                (static_cast<uint64_t>(i) +
                 static_cast<uint64_t>(static_cast<int64_t>(sep.size()))) &
                UINT64_C(9223372036854775807))),
            s.size())))));
  }
  return std::optional<std::pair<std::string, std::string>>();
}

List<std::string> Str::lines(const std::string &s) {
  if (is_empty(std::string_view{s})) {
    return List<std::string>::nil();
  }
  int64_t n = static_cast<int64_t>(
      (static_cast<uint64_t>(static_cast<int64_t>(std::string_view{s}.size())) -
       1) &
      UINT64_C(9223372036854775807));
  return split(
      std::string_view("\n"),
      static_cast<int64_t>(
          static_cast<std::size_t>(n) <
          std::string_view{s}.size() ? static_cast<unsigned char>(
                                           std::string_view{s}[
                                               static_cast<std::size_t>(n)])
                                     : 0) ==
      INT64_C(10) ? std::string(std::string(std::string_view{s}.substr(
                        std::min(0uz, std::string_view{s}.size()),
                        static_cast<std::size_t>(n) - 0uz)))
                  : std::string(s));
}

List<std::string> Str::words_from(std::string_view s, int64_t i) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<std::string>> _root{};
  std::shared_ptr<List<std::string>> *_write = nullptr;
  while (true) {
    int64_t a = static_cast<int64_t>(
        std::min(s.find_first_not_of(std::string_view{spaces},
                                     static_cast<std::size_t>(i)),
                 s.size()));
    if (a < static_cast<int64_t>(s.size())) {
      int64_t b = static_cast<int64_t>(
          std::min(s.find_first_of(std::string_view{spaces},
                                   static_cast<std::size_t>(a)),
                   s.size()));
      auto _cell = List<std::string>::Cons(
          std::string(s.substr(std::min(static_cast<std::size_t>(a), s.size()),
                               static_cast<std::size_t>(b) -
                               static_cast<std::size_t>(a))),
          nullptr);
      List<std::string> &_node =
          _write ? *(*_write =
                         std::make_shared<List<std::string>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<std::string>::Cons>(_node.v_mut()).l;
      i = b;
    } else {
      auto _value = List<std::string>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<std::string>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
  }
  return std::move(*_root);
}

List<std::string> Str::words(std::string_view s) {
  return words_from(s, INT64_C(0));
}

std::string Str::join_onto(std::string s, const std::string &sep,
                           const List<std::string> &l) {
  const List<std::string> *cur_l = &l;
  std::string cur_s = std::move(s);
  while (const auto *c = std::get_if<List<std::string>::Cons>(&cur_l->v())) {
    const auto &[t, l0] = *c;
    cur_l = l0.get();
    cur_s =
        ((std::move(cur_s) + sep).substr(0, 16777211) + t).substr(0, 16777211);
  }
  return cur_s;
}

std::string Str::join(const std::string &sep, const List<std::string> &l) {
  if (std::holds_alternative<List<std::string>::Nil>(l.v())) {
    return "";
  }
  const auto &[s, l0] = std::get<List<std::string>::Cons>(l.v());
  return join_onto(s, sep, *l0);
}

std::string Str::replace_all(std::string_view old, const std::string &new_,
                             const std::string &s) {
  return join(new_, split(old, s));
}

int64_t Str::lower_byte(int64_t b) {
  if (INT64_C(65) <= b && b <= INT64_C(90)) {
    return static_cast<int64_t>((static_cast<uint64_t>(b) + 32) &
                                UINT64_C(9223372036854775807));
  }
  return b;
}

int64_t Str::upper_byte(int64_t b) {
  if (INT64_C(97) <= b && b <= INT64_C(122)) {
    return static_cast<int64_t>((static_cast<uint64_t>(b) - 32) &
                                UINT64_C(9223372036854775807));
  }
  return b;
}

std::string Str::lower(std::string_view s) {
  return fold<std::string>(
      [](std::string t, int64_t b) -> std::string {
        return (std::move(t) + static_cast<char>(lower_byte(b))).substr(
                                   0, 16777211);
      },
      s,
      "");
}

std::string Str::upper(std::string_view s) {
  return fold<std::string>(
      [](std::string t, int64_t b) -> std::string {
        return (std::move(t) + static_cast<char>(upper_byte(b))).substr(
                                   0, 16777211);
      },
      s,
      "");
}

std::optional<int64_t> Str::add_digit(std::optional<int64_t> n, int64_t b) {
  if (n.has_value()) {
    const int64_t &n0 = *n;
    if (INT64_C(48) <= b && b <= INT64_C(57)) {
      int64_t d = static_cast<int64_t>((static_cast<uint64_t>(b) - 48) &
                                       UINT64_C(9223372036854775807));
      if (n0 < INT64_C(922337203685477580) ||
          (n0 == INT64_C(922337203685477580) && d <= INT64_C(7))) {
        return std::make_optional<int64_t>(static_cast<int64_t>(
            (static_cast<uint64_t>(
                 static_cast<int64_t>((static_cast<uint64_t>(n0) * 10) &
                                      UINT64_C(9223372036854775807))) +
             static_cast<uint64_t>(d)) &
            UINT64_C(9223372036854775807)));
      }
      return std::optional<int64_t>();
    }
    return std::optional<int64_t>();
  }
  return std::optional<int64_t>();
}

std::optional<int64_t> Str::to_int(std::string_view s) {
  if (is_empty(s)) {
    return std::optional<int64_t>();
  }
  return fold<std::optional<int64_t>>(add_digit, s,
                                      std::make_optional<int64_t>(INT64_C(0)));
}

std::optional<std::pair<std::string, int64_t>>
StringsTest::setting(std::string_view line) {
  auto _cs = Str::split_first(std::string_view("="), line);
  if (_cs.has_value()) {
    const std::pair<std::string, std::string> &p = *_cs;
    const auto &[name, value] = p;
    auto _cs1 =
        Str::to_int(std::string_view{Str::trim(std::string_view{value})});
    if (_cs1.has_value()) {
      const int64_t &n = *_cs1;
      return std::make_optional<std::pair<std::string, int64_t>>(
          std::make_pair(Str::trim(std::string_view{name}), n));
    }
    return std::optional<std::pair<std::string, int64_t>>();
  } else {
    return std::optional<std::pair<std::string, int64_t>>();
  }
}

std::string StringsTest::backwards(std::string_view s) {
  return Str::join(" ", Str::words(s).rev());
}

std::string StringsTest::join_two(const std::string &sep, const std::string &a,
                                  const std::string &b) {
  return Str::join(sep,
                   List<std::string>::cons(
                       a,
                       List<std::string>::cons(b, List<std::string>::nil())));
}

uint64_t StringsTest::count_parts(std::string_view sep, const std::string &s) {
  return Str::split(sep, s).length();
}

int64_t StringsTest::mix(int64_t h, int64_t b) {
  return static_cast<int64_t>((
      static_cast<uint64_t>(static_cast<int64_t>(
          (static_cast<uint64_t>(h) * UINT64_C(1099511628211)) &
          UINT64_C(9223372036854775807))) +
      static_cast<uint64_t>(static_cast<int64_t>(
          (static_cast<uint64_t>(b) + 1) & UINT64_C(9223372036854775807)))) &
                              UINT64_C(9223372036854775807));
}

int64_t StringsTest::mix_text(int64_t h, std::string_view s) {
  return mix(Str::fold<int64_t>(mix, s, h), static_cast<int64_t>(s.size()));
}

int64_t StringsTest::mix_texts(int64_t h, const List<std::string> &l) {
  const List<std::string> *cur_l = &l;
  while (const auto *c = std::get_if<List<std::string>::Cons>(&cur_l->v())) {
    const auto &[s, l0] = *c;
    cur_l = l0.get();
    h = mix_text(h, std::string_view{s});
  }
  return mix(h, INT64_C(0));
}

int64_t StringsTest::mix_answer(int64_t h, const StringsTest::answer &a) {
  if (std::holds_alternative<StringsTest::answer::Is>(a.v())) {
    const auto &[b] = std::get<StringsTest::answer::Is>(a.v());
    return mix(h, b ? INT64_C(2) : INT64_C(1));
  } else if (std::holds_alternative<StringsTest::answer::At>(a.v())) {
    const auto &[i] = std::get<StringsTest::answer::At>(a.v());
    return mix(mix(h, INT64_C(3)), i);
  } else if (std::holds_alternative<StringsTest::answer::Maybe>(a.v())) {
    const auto &[i0] = std::get<StringsTest::answer::Maybe>(a.v());
    return i0.has_value() ? mix(mix(h, INT64_C(4)), *i0) : mix(h, INT64_C(5));
  } else if (std::holds_alternative<StringsTest::answer::Text>(a.v())) {
    const auto &[s] = std::get<StringsTest::answer::Text>(a.v());
    return mix_text(mix(h, INT64_C(6)), std::string_view{s});
  } else if (std::holds_alternative<StringsTest::answer::Texts>(a.v())) {
    const auto &[l] = std::get<StringsTest::answer::Texts>(a.v());
    return mix_texts(mix(h, INT64_C(7)), l);
  } else {
    const auto &[p] = std::get<StringsTest::answer::Pair>(a.v());
    if (p.has_value()) {
      const std::pair<std::string, std::string> &p0 = *p;
      const auto &[s, t] = p0;
      return mix_text(mix_text(mix(h, INT64_C(8)), std::string_view{s}),
                      std::string_view{t});
    } else {
      return mix(h, INT64_C(9));
    }
  }
}

int64_t StringsTest::mix_answers(int64_t h,
                                 const List<StringsTest::answer> &l) {
  const List<StringsTest::answer> *cur_l = &l;
  while (const auto *c =
             std::get_if<List<StringsTest::answer>::Cons>(&cur_l->v())) {
    const auto &[a, l0] = *c;
    cur_l = l0.get();
    h = mix_answer(h, a);
  }
  return h;
}

List<StringsTest::answer>
StringsTest::answers(std::string s, const std::string &t, const std::string &u,
                     int64_t i, int64_t j) {
  return List<StringsTest::answer>::cons(
      answer::is(std::string_view{s} == std::string_view{t}),
      List<StringsTest::answer>::cons(answer::is(std::string_view{s} == std::string_view{s}), List<StringsTest::answer>::cons(answer::is(std::string_view{s}.starts_with(std::string_view{t})), List<StringsTest::answer>::cons(answer::is(std::string_view{s}.ends_with(std::string_view{t})), List<StringsTest::answer>::cons(answer::at(static_cast<int64_t>(std::min(std::string_view{s}.find(std::string_view{t}, static_cast<std::size_t>(i)), std::string_view{s}.size()))), List<StringsTest::answer>::cons(answer::at(static_cast<int64_t>(std::min(std::string_view{s}.find_first_of(std::string_view{t}, static_cast<std::size_t>(i)), std::string_view{s}.size()))), List<StringsTest::answer>::cons(answer::at(static_cast<int64_t>(std::min(std::string_view{s}.find_first_not_of(std::string_view{t}, static_cast<std::size_t>(i)), std::string_view{s}.size()))), List<StringsTest::answer>::cons(answer::at(static_cast<int64_t>(std::string_view{s}.find_last_not_of(std::string_view{t}) + 1)), List<StringsTest::answer>::cons(answer::text((s + t).substr(0, 16777211)), List<StringsTest::answer>::cons(answer::text((s + static_cast<char>(i)).substr(0, 16777211)), List<StringsTest::answer>::cons(answer::text(std::string(std::string_view{s}.substr(std::min(static_cast<std::size_t>(i), std::string_view{s}.size()), static_cast<std::size_t>(j) - static_cast<std::size_t>(i)))), List<StringsTest::answer>::cons(answer::text(std::string(std::string_view{s}.substr(std::min(static_cast<std::size_t>(i), std::string_view{s}.size())))), List<StringsTest::answer>::cons(answer::text(std::to_string(i)), List<StringsTest::answer>::cons(answer::is(Str::is_empty(std::string_view{s})), List<StringsTest::answer>::cons(answer::maybe(Str::find(std::string_view{t}, std::string_view{s})), List<StringsTest::answer>::cons(answer::is(Str::contains(std::string_view{t}, std::string_view{s})), List<StringsTest::answer>::cons(answer::text(Str::trim_start(std::string_view{s})), List<StringsTest::answer>::cons(answer::text(Str::trim_end(std::string_view{s})), List<StringsTest::answer>::cons(answer::text(Str::trim(std::string_view{s})), List<StringsTest::answer>::cons(answer::texts(Str::split(std::string_view{t}, s)), List<StringsTest::answer>::cons(answer::pair(Str::split_first(std::string_view{t}, std::string_view{s})), List<StringsTest::answer>::cons(answer::texts(Str::lines(s)), List<StringsTest::answer>::cons(answer::texts(Str::words(std::string_view{s})), List<StringsTest::answer>::cons(answer::text(Str::join(t, List<std::string>::cons(s, List<std::string>::cons(u, List<std::string>::cons(s, List<std::string>::nil()))))), List<StringsTest::answer>::cons(answer::text(Str::replace_all(std::string_view{t}, u, s)), List<StringsTest::answer>::cons(answer::text(Str::lower(std::string_view{s})), List<StringsTest::answer>::cons(answer::text(Str::upper(std::string_view{s})), List<StringsTest::answer>::cons(answer::maybe(Str::to_int(std::string_view{s})), List<StringsTest::answer>::cons(answer::maybe(Str::to_int(std::string_view{std::to_string(i)})), List<StringsTest::answer>::cons(answer::text(Str::join(t, Str::split(std::string_view{t}, s))), List<StringsTest::answer>::nil()))))))))))))))))))))))))))))));
}

int64_t StringsTest::random(int64_t seed) {
  return static_cast<int64_t>(
      static_cast<uint64_t>(static_cast<int64_t>(
          (static_cast<uint64_t>(static_cast<int64_t>(
               (static_cast<uint64_t>(seed) * UINT64_C(6364136223846793005)) &
               UINT64_C(9223372036854775807))) +
           UINT64_C(1442695040888963407)) &
          UINT64_C(9223372036854775807))) >> 1);
}

int64_t StringsTest::below(int64_t n, int64_t seed) {
  int64_t lsr1 = static_cast<int64_t>(static_cast<uint64_t>(seed) >> 20);
  return n == 0 ? lsr1 : lsr1 % (n | (n == 0));
}

std::string StringsTest::some_bytes(std::string_view alphabet, uint64_t n,
                                    int64_t seed) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    int64_t seed;
    uint64_t n;
  };

  struct _after_some_bytes {
    int64_t seed;
  };

  using _frame = std::variant<_call, _after_some_bytes>;
  std::string _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{seed, n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [seed, n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = "";
      } else {
        uint64_t n0 = n - 1;
        if (below(INT64_C(8), seed) == INT64_C(0)) {
          _result = "";
        } else {
          _stack.emplace_back(_after_some_bytes{seed});
          _stack.emplace_back(_call{random(random(seed)), n0});
        }
      }
    } else {
      auto [seed] = std::move(std::get<_after_some_bytes>(_popped));
      _stack.pop_back();
      auto below1 = below(static_cast<int64_t>(alphabet.size()), random(seed));
      _result =
          (std::string(
               static_cast<std::size_t>(std::min<int64_t>(INT64_C(1),
                                                          16777211)),
               static_cast<char>(static_cast<int64_t>(
                   static_cast<std::size_t>(below1) <
                   alphabet.size() ? static_cast<unsigned char>(alphabet[
                                         static_cast<std::size_t>(below1)])
                                   : 0))) +
           std::move(_result))
              .substr(0, 16777211);
    }
  }
  return _result;
}

int64_t StringsTest::some_position(int64_t seed) {
  if (below(INT64_C(9), seed) == INT64_C(0)) {
    return static_cast<int64_t>(
        (0 - static_cast<uint64_t>(below(INT64_C(3), random(seed)))) &
        UINT64_C(9223372036854775807));
  }
  return below(INT64_C(14), random(seed));
}

std::string StringsTest::pick(const List<std::string> &l, int64_t i) {
  const List<std::string> *cur_l = &l;
  while (const auto *c = std::get_if<List<std::string>::Cons>(&cur_l->v())) {
    const auto &[s, l0] = *c;
    if (i == INT64_C(0)) {
      return s;
    }
    i = static_cast<int64_t>((static_cast<uint64_t>(i) - 1) &
                             UINT64_C(9223372036854775807));
    cur_l = l0.get();
  }
  return "";
}

int64_t StringsTest::case_(int64_t n) {
  int64_t r0 = random(random(n));
  int64_t r1 = random(r0);
  int64_t r2 = random(r1);
  int64_t r3 = random(r2);
  int64_t r4 = random(r3);
  std::string alphabet = pick(alphabets, false ? n : n % (INT64_C(8) | false));
  return mix_answers(INT64_C(0),
                     answers(some_bytes(std::string_view{alphabet}, 24, r0),
                             some_bytes(std::string_view{alphabet}, 3, r1),
                             some_bytes(std::string_view{alphabet}, 4, r2),
                             some_position(r3), some_position(r4)));
}

std::optional<int64_t> StringsTest::first_difference(int64_t n,
                                                     const List<int64_t> &l) {
  const List<int64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<int64_t>::Cons>(&cur_l->v())) {
    const auto &[h, l0] = *c;
    if (case_(n) == h) {
      cur_l = l0.get();
      n = static_cast<int64_t>((static_cast<uint64_t>(n) + 1) &
                               UINT64_C(9223372036854775807));
    } else {
      return std::make_optional<int64_t>(n);
    }
  }
  return std::optional<int64_t>();
}

std::optional<int64_t> StringsTest::differs() {
  return first_difference(INT64_C(0), expected);
}
