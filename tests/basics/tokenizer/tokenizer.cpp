#include "tokenizer.h"

std::pair<std::optional<std::basic_string_view<char>>,
          std::basic_string_view<char>>
Tokenizer::next_token(std::basic_string_view<char> input,
                      std::basic_string_view<char> soft,
                      std::basic_string_view<char> hard) {
  uint64_t fuel = static_cast<uint64_t>(input.length());
  int64_t index = INT64_C(0);
  const std::basic_string_view<char> &s = input;
  // Tail recursion as a loop.
  std::basic_string_view<char> cur_s = s;
  int64_t cur_index = index;
  uint64_t cur_fuel = fuel;
  while (!(cur_s.length() == INT64_C(0))) {
    if (cur_fuel == 0) {
      return std::make_pair(
          std::make_optional<std::basic_string_view<char>>(cur_s),
          std::string_view(nullptr, 0));
    }
    uint64_t fuel_ = cur_fuel - 1;
    int64_t c =
        cur_index >= 0 &&
        cur_index < static_cast<int64_t>(cur_s.length()) ? static_cast<int64_t>(
                                                               static_cast<
                                                                   unsigned char>(
                                                                   cur_s[
                                                                       cur_index]))
                                                         : 0;
    if (hard.contains(static_cast<char>(c))) {
      auto _once1 =
          static_cast<int64_t>((static_cast<uint64_t>(cur_index) + 1) &
                               UINT64_C(9223372036854775807));
      return std::make_pair(
          std::make_optional<std::basic_string_view<char>>(
              true &&
              INT64_C(0) <= static_cast<int64_t>(cur_s.length())
                  ? cur_s.substr(INT64_C(0), cur_index)
                  : std::basic_string_view<char>()),
          _once1 >= 0 &&
          _once1 <= static_cast<int64_t>(cur_s.length())
              ? cur_s.substr(
                    _once1,
                    static_cast<int64_t>(
                        (static_cast<uint64_t>(input.length()) -
                         static_cast<uint64_t>(static_cast<int64_t>(
                             (static_cast<uint64_t>(cur_index) + 1) &
                             UINT64_C(9223372036854775807)))) &
                        UINT64_C(9223372036854775807)))
              : std::basic_string_view<char>());
    }
    if (soft.contains(static_cast<char>(c))) {
      if (cur_index == INT64_C(0)) {
        cur_s =
            true &&
            INT64_C(1) <= static_cast<int64_t>(cur_s.length())
                ? cur_s.substr(INT64_C(1),
                               static_cast<int64_t>(
                                   (static_cast<uint64_t>(input.length()) - 1) &
                                   UINT64_C(9223372036854775807)))
                : std::basic_string_view<char>();
        cur_index = INT64_C(0);
        cur_fuel = fuel_;
      } else {
        auto _once2 =
            static_cast<int64_t>((static_cast<uint64_t>(cur_index) + 1) &
                                 UINT64_C(9223372036854775807));
        return std::make_pair(
            std::make_optional<std::basic_string_view<char>>(
                true &&
                INT64_C(0) <=
                static_cast<int64_t>(cur_s.length())
                    ? cur_s.substr(INT64_C(0), cur_index)
                    : std::basic_string_view<char>()),
            _once2 >= 0 &&
            _once2 <= static_cast<int64_t>(cur_s.length())
                ? cur_s.substr(_once2,
                               static_cast<int64_t>((
                                   static_cast<uint64_t>(input.length()) -
                                   static_cast<uint64_t>(static_cast<int64_t>(
                                       (static_cast<uint64_t>(cur_index) + 1) &
                                       UINT64_C(9223372036854775807)))) &
                                                    UINT64_C(
                                                        9223372036854775807)))
                : std::basic_string_view<char>());
      }
    } else {
      cur_index = static_cast<int64_t>((static_cast<uint64_t>(cur_index) + 1) &
                                       UINT64_C(9223372036854775807));
      cur_fuel = fuel_;
    }
  }
  return std::make_pair(std::optional<std::basic_string_view<char>>(),
                        std::string_view(nullptr, 0));
}

List<std::basic_string_view<char>>
Tokenizer::list_tokens(const std::basic_string_view<char> &input,
                       std::basic_string_view<char> soft,
                       std::basic_string_view<char> hard) {
  auto aux_impl = [&](auto &_self_aux, uint64_t fuel,
                      std::basic_string_view<char> rest)
      -> List<std::basic_string_view<char>> {
    if (fuel == 0) {
      return List<std::basic_string_view<char>>::nil();
    }
    uint64_t fuel_ = fuel - 1;
    std::pair<std::optional<std::basic_string_view<char>>,
              std::basic_string_view<char>> t =
        next_token(std::move(rest), soft, hard);
    auto _cs = std::move(t.first);
    return _cs.has_value() ? List<std::basic_string_view<char>>::cons(
                                 *_cs, _self_aux(_self_aux, fuel_,
                                                 std::move(t.second)))
                           : List<std::basic_string_view<char>>::nil();
  };
  uint64_t fuel0 = static_cast<uint64_t>(input.length());
  std::basic_string_view<char> rest0 = input;
  return aux_impl(aux_impl, fuel0, std::move(rest0));
}
